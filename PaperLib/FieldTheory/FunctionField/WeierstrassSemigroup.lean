module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Eisenstein
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-!
# Multipoint Weierstrass Semigroups, Minimal Generating Sets, and Divisor Restriction

Single-place and multipoint Weierstrass semigroups on algebraic function fields over `TauCeti`,
together with Maharaj's floor-ramification subfield divisor restriction descending Riemann–Roch
spaces along finite extensions of function fields.

## Main declarations

* Single-place numerical semigroup and restriction fibers (`TauCeti.Place`):
  `weierstrassSemigroup`, `isPoleNumber_iff_exists_poles_eq`,
  `isNumericalSemigroup_weierstrassSemigroup`, `numericalGaps_weierstrassSemigroup`,
  `coe_weierstrassGaps_eq_numericalGaps`, `numericalGenus_weierstrassSemigroup`,
  `weierstrassMultiplicity`, `weierstrassFrobenius`, `weierstrassFrobenius_eq_max'`,
  `IsSymmetricWeierstrass`, `isSymmetricWeierstrass_iff_isSymmetricNumerical`,
  `nonempty_toFinset_restrict_eq`.
* Subspace avoidance (`Submodule`): `Submodule.exists_forall_notMem_of_ne_top`.
* Multipoint Weierstrass semigroups, Carvalho–Torres theory, Matthews' generating sets,
  Castellanos–Tizziotti criterion, and Homma's lemma (`FunctionField.Weierstrass`):
  `multipointWeierstrassDivisor`, `multipointWeierstrassSemigroup`, `multipointWeierstrassGaps`,
  `dim_multipointWeierstrassDivisor_eq_add_one_of_mem`,
  `mem_multipointWeierstrassSemigroup_iff_dim`, `mem_multipointWeierstrassGaps_iff_dim`,
  `add_mem_multipointWeierstrassSemigroup`, `sup_mem_multipointWeierstrassSemigroup`,
  `IsMinimalInFiber`, `multipointGamma`, `exists_isMinimalInFiber_iff_forall`,
  `mem_multipointGamma_iff_dim`, `isGap_of_mem_multipointGamma`,
  `bijOn_eval_zero_multipointGamma_pair`, `eq_multipointGamma_pair_of_bijOn`,
  `eq_multipointGamma_pair_of_perm`, `tupleExtend`, `tupleRestrict`,
  `multipointMinimalGeneratingSet`, `exists_mem_multipointMinimalGeneratingSet_le`,
  `multipointWeierstrassSemigroup_eq_sup_minimalGeneratingSet`, and concrete `RatFunc (ZMod 2)`
  witnesses.
* Maharaj's subfield divisor restriction (`TauCeti.Divisor`): `restrictSubfield`,
  `coeff_restrictSubfield`, `le_coeff_restrictSubfield_iff`,
  `coeff_restrictSubfield_of_isTotallyRamified`, `algebraMap_mem_riemannRochSpace_iff`,
  `comap_riemannRochSpace_eq`.

## References

* Huachao Zhang, Chang-An Zhao, *Weierstrass semigroups at totally ramified places of degree one
  on linearized function fields*, arXiv:2605.29311 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial
open TauCeti.AlgebraicGeometry

namespace Submodule
private lemma enat_card_units_add_one (k : Type*) [Field k] : ENat.card kˣ + 1 = ENat.card k := by
  classical
  let e : kˣ ⊕ Unit ≃ k :=
    { toFun := Sum.elim (fun u ↦ (u : k)) (fun _ ↦ 0)
      invFun := fun x ↦ if hx : x = 0 then Sum.inr () else Sum.inl (Units.mk0 x hx)
      left_inv := by rintro (u | ⟨⟩) <;> simp [Units.ne_zero]
      right_inv := fun x ↦ by by_cases hx : x = 0 <;> simp [hx] }
  rw [← ENat.card_congr e, ENat.card_sum, ENat.card_eq_coe_fintype_card (α := Unit),
    Fintype.card_unit, Nat.cast_one]

/-- **Linear-subspace avoidance**: if `(s : ℕ∞) ≤ ENat.card k`, then no `s` proper `k`-linear
subspaces `W 0, …, W (s - 1)` of a `k`-vector space `V` can cover `V`. -/
theorem exists_forall_notMem_of_ne_top {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {s : ℕ} (hs : (s : ℕ∞) ≤ ENat.card k) (W : Fin s → Submodule k V) (hW : ∀ i, W i ≠ ⊤) :
    ∃ v : V, ∀ i : Fin s, v ∉ W i := by
  classical
  induction s with
  | zero => exact ⟨0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih ((Nat.cast_le.mpr (Nat.le_succ m)).trans hs)
      (fun j ↦ W j.castSucc) (fun j ↦ hW j.castSucc)
    by_cases hum : u ∈ W (Fin.last m); swap
    · exact ⟨u, Fin.lastCases hum hu⟩
    have hex_w : ∃ w : V, w ∉ W (Fin.last m) := by
      by_contra h_all; push Not at h_all; exact hW (Fin.last m) (eq_top_iff'.mpr h_all)
    obtain ⟨w, hwm⟩ := hex_w
    by_cases hw_all : ∀ j : Fin m, w ∉ W j.castSucc
    · exact ⟨w, Fin.lastCases hwm hw_all⟩
    push Not at hw_all; obtain ⟨j₀, hwj₀⟩ := hw_all
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Fin.pos j₀).ne'
    have hex_c : ∃ c : kˣ, ∀ j : Fin m, j ≠ j₀ → u + (c : k) • w ∉ W j.castSucc := by
      by_contra hbad; push Not at hbad
      let f : kˣ → {j : Fin m // j ≠ j₀} := fun c ↦ ⟨(hbad c).choose, (hbad c).choose_spec.1⟩
      have hf_mem : ∀ c : kˣ, u + (c : k) • w ∈ W (f c).val.castSucc :=
        fun c ↦ (hbad c).choose_spec.2
      have h_inj : Function.Injective f := fun c₁ c₂ hfeq ↦ by
        by_contra hcne
        have h1 := hf_mem c₁; have h2 : u + (c₂ : k) • w ∈ W (f c₁).val.castSucc := hfeq ▸ hf_mem c₂
        have hsub : ((c₁ : k) - (c₂ : k)) • w ∈ W (f c₁).val.castSucc := by
          have hd := (W (f c₁).val.castSucc).sub_mem h1 h2
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at hd
        have hne_c : (c₁ : k) - (c₂ : k) ≠ 0 := sub_ne_zero.mpr (Units.val_inj.not.mpr hcne)
        have hw_in : w ∈ W (f c₁).val.castSucc := by
          have hsm := (W (f c₁).val.castSucc).smul_mem ((c₁ : k) - (c₂ : k))⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ hne_c, one_smul] at hsm
        have hd := (W (f c₁).val.castSucc).sub_mem h1 ((W (f c₁).val.castSucc).smul_mem
            (c₁ : k) hw_in)
        rw [add_sub_cancel_right] at hd; exact hu (f c₁).val hd
      have hcard_le : ENat.card kˣ ≤ ((m - 1 : ℕ) : ℕ∞) :=
        (ENat.card_le_card_of_injective h_inj).trans_eq <| by
          rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
            Fintype.card_unique]
      have hm1 : ((m - 1 : ℕ) : ℕ∞) + 1 = (m : ℕ∞) := mod_cast Nat.sub_add_cancel hm_pos
      have hcontra := hs.trans <| (enat_card_units_add_one k).symm.le.trans <|
        (add_le_add_left hcard_le 1).trans_eq hm1
      exact absurd (Nat.cast_le.mp hcontra) (by omega)
    obtain ⟨c, hc⟩ := hex_c
    refine ⟨u + (c : k) • w, Fin.lastCases (fun hlast ↦ ?_) (fun j ↦ ?_)⟩
    · have hcw := (W (Fin.last m)).sub_mem hlast hum; rw [add_sub_cancel_left] at hcw
      have hsm := (W (Fin.last m)).smul_mem ((c⁻¹ : kˣ) : k) hcw
      rw [smul_smul, Units.inv_mul, one_smul] at hsm; exact hwm hsm
    · rcases eq_or_ne j j₀ with rfl | hjne
      · intro hj_in
        have hd := (W j.castSucc).sub_mem hj_in ((W j.castSucc).smul_mem (c : k) hwj₀)
        rw [add_sub_cancel_right] at hd; exact hu j hd
      · exact hc j hjne
end Submodule

namespace TauCeti.Place
section SinglePlace
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
/-- The **Weierstrass semigroup** `H(P) ≤ ℕ` of pole numbers at a place `P` of `F / k`. -/
def weierstrassSemigroup (P : Place k F) : AddSubmonoid ℕ where
  carrier := {n : ℕ | P.IsPoleNumber n}
  zero_mem' := P.isPoleNumber_zero
  add_mem' ha hb := ha.add hb

theorem weierstrassSemigroup_def (P : Place k F) :
    (P.weierstrassSemigroup : Set ℕ) = {n : ℕ | P.IsPoleNumber n} := by rfl

@[simp, grind =] theorem mem_weierstrassSemigroup_iff {P : Place k F} {n : ℕ} :
    n ∈ P.weierstrassSemigroup ↔ P.IsPoleNumber n := Iff.rfl

/-- A natural number `n` is a pole number at `P` iff some `z : Fˣ` has `(z)_∞ = n P`. -/
theorem isPoleNumber_iff_exists_poles_eq (P : Place k F) (hF : IsFunctionField k F) (n : ℕ) :
    P.IsPoleNumber n ↔ ∃ z : Fˣ, Divisor.poles hF z = (n : ℤ) • WeilDivisor.ofPoint P := by
  refine ⟨fun hn ↦ ?_, ?_⟩
  · obtain ⟨x, hx0, hxP, hxQ⟩ := (P.isPoleNumber_iff n).mp hn
    exact ⟨Units.mk0 x hx0, Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF hxP hxQ⟩
  · rintro ⟨z, hz⟩; rcases eq_or_ne n 0 with rfl | hn0
    · exact P.isPoleNumber_zero
    · refine (P.isPoleNumber_iff n).mpr ⟨z, z.ne_zero, ?_, fun Q hQP ↦ ?_⟩
      · have hP := congrArg (·.coeff P) hz; simp only [Divisor.coeff_poles,
          WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hP; omega
      · have hQ := congrArg (·.coeff Q) hz; simp only [Divisor.coeff_poles,
          WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero] at hQ; omega

/-- Over an integrally closed constant field, `P.weierstrassSemigroup` is a numerical semigroup. -/
theorem isNumericalSemigroup_weierstrassSemigroup (P : Place k F) (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) : P.weierstrassSemigroup.IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_iff_exists_bound _).mpr ⟨2 * genus k F, fun n hn ↦ by
    have hngap := P.not_isGap_of_two_mul_genus_le hF hex hn
    rwa [P.isGap_iff_not_isPoleNumber, not_not, ← mem_weierstrassSemigroup_iff] at hngap⟩

/-- The numerical gaps of `P.weierstrassSemigroup` are precisely `{n : ℕ | P.IsGap n}`. -/
theorem numericalGaps_weierstrassSemigroup (P : Place k F) :
    P.weierstrassSemigroup.numericalGaps = {n : ℕ | P.IsGap n} := by ext n; simp

/-- Over an integrally closed constant field, `(P.weierstrassGaps : Set ℕ)` equals
`P.weierstrassSemigroup.numericalGaps`. -/
theorem coe_weierstrassGaps_eq_numericalGaps (P : Place k F) (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    (P.weierstrassGaps : Set ℕ) = P.weierstrassSemigroup.numericalGaps := by
  ext n; simp [numericalGaps_weierstrassSemigroup, P.mem_weierstrassGaps_iff_isGap hF hex]

/-- At a rational place `P`, `P.weierstrassSemigroup.numericalGenus = genus k F`. -/
theorem numericalGenus_weierstrassSemigroup {P : Place k F} (hF : IsFunctionField k F)
    (hP : P.degree = 1) : P.weierstrassSemigroup.numericalGenus = genus k F := by
  rw [AddSubmonoid.numericalGenus_def,
    ← P.coe_weierstrassGaps_eq_numericalGaps hF (P.isIntegrallyClosedIn_of_degree_eq_one hP),
    Set.ncard_coe_finset, P.card_weierstrassGaps hF hP]

/-- The **Weierstrass multiplicity** (least positive pole number) of a place `P`. -/
noncomputable def weierstrassMultiplicity (P : Place k F) : ℕ :=
  P.weierstrassSemigroup.numericalMultiplicity

theorem weierstrassMultiplicity_def (P : Place k F) :
    P.weierstrassMultiplicity = P.weierstrassSemigroup.numericalMultiplicity := by rfl

/-- The integer-valued **Weierstrass Frobenius number** `c(H(P)) - 1` of a place `P`. -/
noncomputable def weierstrassFrobenius (P : Place k F) : ℤ :=
  P.weierstrassSemigroup.numericalFrobenius

theorem weierstrassFrobenius_def (P : Place k F) :
    P.weierstrassFrobenius = P.weierstrassSemigroup.numericalFrobenius := by rfl

/-- At a rational place in positive genus `1 ≤ genus k F`, `P.weierstrassGaps` is nonempty. -/
theorem weierstrassGaps_nonempty_of_one_le_genus {P : Place k F} (hF : IsFunctionField k F)
    (hP : P.degree = 1) (hg : 1 ≤ genus k F) : P.weierstrassGaps.Nonempty :=
  ⟨1, P.one_mem_weierstrassGaps hF (P.isIntegrallyClosedIn_of_degree_eq_one hP) hP hg⟩

/-- At a rational place `P` with `hne : P.weierstrassGaps.Nonempty`, `P.weierstrassFrobenius`
equals `((P.weierstrassGaps.max' hne : ℕ) : ℤ)`. -/
theorem weierstrassFrobenius_eq_max' {P : Place k F} (hF : IsFunctionField k F)
    (hP : P.degree = 1) (hne : P.weierstrassGaps.Nonempty) :
    P.weierstrassFrobenius = ((P.weierstrassGaps.max' hne : ℕ) : ℤ) := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  rw [weierstrassFrobenius_def, AddSubmonoid.numericalFrobenius_eq_natCast_iff]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · have hgap := (P.mem_weierstrassGaps_iff_isGap hF hex _).mp (Finset.max'_mem _ hne)
    rwa [mem_weierstrassSemigroup_iff, ← P.isGap_iff_not_isPoleNumber]
  · by_contra hmnot
    rw [mem_weierstrassSemigroup_iff, ← P.isGap_iff_not_isPoleNumber,
      ← P.mem_weierstrassGaps_iff_isGap hF hex] at hmnot
    exact absurd (Finset.le_max' P.weierstrassGaps m hmnot) (by omega)

/-- A place `P` is **Weierstrass-symmetric** if `P.weierstrassFrobenius = 2 * genus k F - 1`. -/
def IsSymmetricWeierstrass (P : Place k F) : Prop :=
  P.weierstrassFrobenius = 2 * (genus k F : ℤ) - 1

@[simp, grind =] theorem isSymmetricWeierstrass_iff {P : Place k F} :
    P.IsSymmetricWeierstrass ↔ P.weierstrassFrobenius = 2 * (genus k F : ℤ) - 1 := Iff.rfl

/-- At a rational place `P`, `P.IsSymmetricWeierstrass` holds iff `P.weierstrassSemigroup` is a
symmetric numerical semigroup (`c(H(P)) = 2 g`). -/
theorem isSymmetricWeierstrass_iff_isSymmetricNumerical {P : Place k F} (hF : IsFunctionField k F)
    (hP : P.degree = 1) :
    P.IsSymmetricWeierstrass ↔ P.weierstrassSemigroup.IsSymmetricNumerical := by
  have hnum := P.isNumericalSemigroup_weierstrassSemigroup hF
    (P.isIntegrallyClosedIn_of_degree_eq_one hP)
  have hgen := P.numericalGenus_weierstrassSemigroup hF hP
  have hfrob := AddSubmonoid.numericalFrobenius_add_one P.weierstrassSemigroup
  rw [isSymmetricWeierstrass_iff, weierstrassFrobenius_def, AddSubmonoid.isSymmetricNumerical_iff,
    and_iff_right hnum, hgen]; omega
end SinglePlace

section RestrictNonempty
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'} [Field k] [Field k'] [Field F]
  [Field F'] [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
  [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
/-- Along any finite extension of function fields, the finite fiber of places of `F' / k'`
restricting to `P : Place k F` is nonempty. -/
theorem nonempty_toFinset_restrict_eq (P : Place k F) (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') :
    (finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset.Nonempty := by
  obtain ⟨Q, hQ⟩ := restrict_surjective_of_finiteDimensional (k := k) (F := F) hF hF' P
  exact ⟨Q, (Set.Finite.mem_toFinset _).mpr hQ⟩
end RestrictNonempty
end TauCeti.Place

namespace FunctionField.Weierstrass
open TauCeti
private lemma two_le_enat_card (k : Type*) [Field k] : (2 : ℕ∞) ≤ ENat.card k :=
  Order.succ_le_of_lt ENat.one_lt_card

private lemma fin_two_injective_of_ne {α : Type*} {a b : α} (h : a ≠ b) :
    Function.Injective ![a, b] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [h.symm]

section Multipoint
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
private theorem dim_lt_of_mem_notMem (hF : IsFunctionField k F) {D E : Divisor k F} (hle : D ≤ E)
    {f : F} (hfE : f ∈ riemannRochSpace E) (hfD : f ∉ riemannRochSpace D) : D.dim < E.dim := by
  have : FiniteDimensional k (riemannRochSpace E) := finiteDimensional_riemannRochSpace hF E
  rw [Divisor.dim_def, Divisor.dim_def]
  exact Submodule.finrank_lt_finrank_of_lt
    (lt_iff_le_and_exists_mem_notMem.mpr ⟨riemannRochSpace_mono hle, f, hfE, hfD⟩)

private theorem exists_mem_notMem_of_dim_lt {D E : Divisor k F} (hle : D ≤ E)
    (hlt : D.dim < E.dim) : ∃ f ∈ riemannRochSpace E, f ∉ riemannRochSpace D :=
  exists_mem_notMem_of_lt (Submodule.lt_of_le_of_finrank_lt_finrank (riemannRochSpace_mono hle)
    (by rwa [← Divisor.dim_def, ← Divisor.dim_def]))

/-- The **multipoint Weierstrass divisor** `∑ i : Fin s, a_i P_i`. -/
noncomputable def multipointWeierstrassDivisor {s : ℕ} (P : Fin s → Place k F)
    (a : Fin s → ℕ) : Divisor k F := ∑ i : Fin s, (a i : ℤ) • WeilDivisor.ofPoint (P i)

theorem multipointWeierstrassDivisor_def {s : ℕ} (P : Fin s → Place k F) (a : Fin s → ℕ) :
    multipointWeierstrassDivisor P a = ∑ i : Fin s, (a i : ℤ) • WeilDivisor.ofPoint (P i) := by rfl

@[simp, grind =] theorem multipointWeierstrassDivisor_zero {s : ℕ} (P : Fin s → Place k F) :
    multipointWeierstrassDivisor P 0 = 0 := by simp [multipointWeierstrassDivisor_def]

/-- `multipointWeierstrassDivisor P` is additive in `a`. -/
theorem multipointWeierstrassDivisor_add {s : ℕ} (P : Fin s → Place k F) (a b : Fin s → ℕ) :
    multipointWeierstrassDivisor P (a + b) =
      multipointWeierstrassDivisor P a + multipointWeierstrassDivisor P b := by
  simp only [multipointWeierstrassDivisor_def, Pi.add_apply, Nat.cast_add, add_smul,
    Finset.sum_add_distrib]

@[simp] theorem multipointWeierstrassDivisor_nonneg {s : ℕ} (P : Fin s → Place k F)
    (a : Fin s → ℕ) : 0 ≤ multipointWeierstrassDivisor P a :=
  Finset.sum_nonneg fun i _ ↦ zsmul_nonneg (WeilDivisor.ofPoint_nonneg (P i)) (Nat.cast_nonneg _)

/-- `multipointWeierstrassDivisor P` is monotone in `a : Fin s → ℕ`. -/
theorem multipointWeierstrassDivisor_mono {s : ℕ} (P : Fin s → Place k F) {a b : Fin s → ℕ}
    (hab : a ≤ b) : multipointWeierstrassDivisor P a ≤ multipointWeierstrassDivisor P b :=
  Finset.sum_le_sum fun i _ ↦
    zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg (P i)) (Nat.cast_le.mpr (hab i))

@[simp] theorem coeff_multipointWeierstrassDivisor_apply {s : ℕ} {P : Fin s → Place k F}
    (hPinj : Function.Injective P) (a : Fin s → ℕ) (i : Fin s) :
    (multipointWeierstrassDivisor P a).coeff (P i) = a i := by
  rw [multipointWeierstrassDivisor_def, WeilDivisor.coeff, sum_apply,
    Finset.sum_eq_single i]
  · change ((a i : ℤ) • WeilDivisor.ofPoint (P i)).coeff (P i) = a i
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
  · intro j _ hji; change ((a j : ℤ) • WeilDivisor.ofPoint (P j)).coeff (P i) = 0
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm), mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Outside `Set.range P`, `multipointWeierstrassDivisor P a` has coefficient `0`. -/
theorem coeff_multipointWeierstrassDivisor_of_forall_ne {s : ℕ} {P : Fin s → Place k F}
    (a : Fin s → ℕ) {Q : Place k F} (hQ : ∀ i : Fin s, Q ≠ P i) :
    (multipointWeierstrassDivisor P a).coeff Q = 0 := by
  rw [multipointWeierstrassDivisor_def, WeilDivisor.coeff, sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change ((a i : ℤ) • WeilDivisor.ofPoint (P i)).coeff Q = 0
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ i), mul_zero]

/-- For injective `P`, `multipointWeierstrassDivisor P` commutes with binary suprema `⊔`. -/
theorem multipointWeierstrassDivisor_sup {s : ℕ} {P : Fin s → Place k F}
    (hPinj : Function.Injective P) (a b : Fin s → ℕ) :
    multipointWeierstrassDivisor P (a ⊔ b) =
      multipointWeierstrassDivisor P a ⊔ multipointWeierstrassDivisor P b :=
  WeilDivisor.ext fun Q ↦ by
    by_cases hQ : ∃ i : Fin s, P i = Q
    · obtain ⟨i, rfl⟩ := hQ; simp [coeff_multipointWeierstrassDivisor_apply hPinj]
    · push Not at hQ; simp [coeff_multipointWeierstrassDivisor_of_forall_ne _ fun i h ↦ hQ i h.symm]

private theorem multipointWeierstrassDivisor_le_sub_ofPoint_iff {s : ℕ} {P : Fin s → Place k F}
    (hPinj : Function.Injective P) {b a : Fin s → ℕ} {j : Fin s} :
    multipointWeierstrassDivisor P b ≤
      multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P j) ↔ b ≤ a ∧ b j < a j := by
  refine ⟨fun h ↦ ⟨fun r ↦ ?_, ?_⟩, fun ⟨hba, hbj⟩ ↦ WeilDivisor.le_iff.mpr fun Q ↦ ?_⟩
  · have hr := WeilDivisor.coeff_le_coeff
      (h.trans (sub_le_self _ (WeilDivisor.ofPoint_nonneg (P j)))) (P r)
    simpa [coeff_multipointWeierstrassDivisor_apply hPinj] using hr
  · have hj := WeilDivisor.coeff_le_coeff h (P j)
    simp only [WeilDivisor.coeff_sub, coeff_multipointWeierstrassDivisor_apply hPinj,
      WeilDivisor.coeff_ofPoint_self] at hj; omega
  · by_cases hQ : ∃ r : Fin s, P r = Q
    · obtain ⟨r, rfl⟩ := hQ
      rw [coeff_multipointWeierstrassDivisor_apply hPinj, WeilDivisor.coeff_sub,
        coeff_multipointWeierstrassDivisor_apply hPinj]
      rcases eq_or_ne r j with rfl | hrj
      · rw [WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hrj), sub_zero]; exact Nat.cast_le.mpr (hba r)
    · push Not at hQ
      have hneQ : ∀ r : Fin s, Q ≠ P r := fun r h ↦ hQ r h.symm
      simp [coeff_multipointWeierstrassDivisor_of_forall_ne _ hneQ,
        WeilDivisor.coeff_ofPoint_of_ne (hneQ j)]

@[simp, grind =] theorem degree_multipointWeierstrassDivisor {s : ℕ} {P : Fin s → Place k F}
    (hP : ∀ i, (P i).degree = 1) (a : Fin s → ℕ) :
    (multipointWeierstrassDivisor P a).degree = ∑ i : Fin s, (a i : ℤ) := by
  rw [multipointWeierstrassDivisor_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hP i]

/-- The **multipoint Weierstrass semigroup** `H(P₁, …, P_s)` of pole-order tuples `(z)_∞ = D_P(a)`.
-/
def multipointWeierstrassSemigroup (hF : IsFunctionField k F) {s : ℕ}
    (P : Fin s → Place k F) : Set (Fin s → ℕ) :=
  {a | ∃ z : Fˣ, Divisor.poles hF z = multipointWeierstrassDivisor P a}

theorem multipointWeierstrassSemigroup_def (hF : IsFunctionField k F) {s : ℕ}
    (P : Fin s → Place k F) : multipointWeierstrassSemigroup hF P =
      {a | ∃ z : Fˣ, Divisor.poles hF z = multipointWeierstrassDivisor P a} := by rfl

@[simp, grind =] theorem mem_multipointWeierstrassSemigroup_iff {hF : IsFunctionField k F} {s : ℕ}
    {P : Fin s → Place k F} {a : Fin s → ℕ} : a ∈ multipointWeierstrassSemigroup hF P ↔
      ∃ z : Fˣ, Divisor.poles hF z = multipointWeierstrassDivisor P a := Iff.rfl

/-- `0` belongs to `multipointWeierstrassSemigroup hF P` (witnessed by `1 : Fˣ`). -/
theorem zero_mem_multipointWeierstrassSemigroup (hF : IsFunctionField k F) {s : ℕ}
    (P : Fin s → Place k F) : 0 ∈ multipointWeierstrassSemigroup hF P :=
  ⟨1, WeilDivisor.ext fun _ ↦ by simp⟩

/-- For `s = 1`, `a ∈ multipointWeierstrassSemigroup hF P ↔ (P 0).IsPoleNumber (a 0)`. -/
theorem mem_multipointWeierstrassSemigroup_fin_one_iff (hF : IsFunctionField k F)
    (P : Fin 1 → Place k F) (a : Fin 1 → ℕ) :
    a ∈ multipointWeierstrassSemigroup hF P ↔ (P 0).IsPoleNumber (a 0) := by
  rw [mem_multipointWeierstrassSemigroup_iff, (P 0).isPoleNumber_iff_exists_poles_eq hF,
    multipointWeierstrassDivisor_def, Fin.sum_univ_one]

/-- The **multipoint Weierstrass gap set** `G(P₁, …, P_s) = (H(P₁, …, P_s))ᶜ`. -/
def multipointWeierstrassGaps (hF : IsFunctionField k F) {s : ℕ}
    (P : Fin s → Place k F) : Set (Fin s → ℕ) := (multipointWeierstrassSemigroup hF P)ᶜ

theorem multipointWeierstrassGaps_def (hF : IsFunctionField k F) {s : ℕ}
    (P : Fin s → Place k F) :
    multipointWeierstrassGaps hF P = (multipointWeierstrassSemigroup hF P)ᶜ := by rfl

@[simp, grind =] theorem mem_multipointWeierstrassGaps_iff {hF : IsFunctionField k F} {s : ℕ}
    {P : Fin s → Place k F} {a : Fin s → ℕ} :
    a ∈ multipointWeierstrassGaps hF P ↔ a ∉ multipointWeierstrassSemigroup hF P := Iff.rfl

private theorem exists_mem_notMem_sub_ofPoint_of_mem (hF : IsFunctionField k F) {s : ℕ}
    {P : Fin s → Place k F} (hPinj : Function.Injective P) {a : Fin s → ℕ}
    (ha : a ∈ multipointWeierstrassSemigroup hF P) (j : Fin s) :
    ∃ f ∈ riemannRochSpace (multipointWeierstrassDivisor P a),
      f ∉ riemannRochSpace (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P j)) := by
  obtain ⟨z, hz⟩ := ha; rcases eq_or_ne (a j) 0 with haj | haj
  · refine ⟨1, one_mem_riemannRochSpace_iff.mpr (multipointWeierstrassDivisor_nonneg P a),
      fun hsub ↦ ?_⟩
    have hord := (mem_riemannRochSpace_iff_neg_le_ord one_ne_zero).mp hsub (P j)
    rw [WeilDivisor.coeff_sub, coeff_multipointWeierstrassDivisor_apply hPinj, haj,
      WeilDivisor.coeff_ofPoint_self, (P j).ord_one] at hord; omega
  · refine ⟨z, hz ▸ mem_riemannRochSpace_poles hF z, fun hsub ↦ ?_⟩
    have hPj := congrArg (·.coeff (P j)) hz
    rw [Divisor.coeff_poles, coeff_multipointWeierstrassDivisor_apply hPinj] at hPj
    have hbound := (mem_riemannRochSpace_iff_neg_le_ord z.ne_zero).mp hsub (P j)
    rw [WeilDivisor.coeff_sub, coeff_multipointWeierstrassDivisor_apply hPinj,
      WeilDivisor.coeff_ofPoint_self] at hbound; omega

private theorem poles_eq_multipointWeierstrassDivisor_of_forall_notMem
    (hF : IsFunctionField k F) {s : ℕ} (hs_pos : 1 ≤ s) {P : Fin s → Place k F}
    (hPinj : Function.Injective P) {a : Fin s → ℕ} {f : F}
    (hfA : f ∈ riemannRochSpace (multipointWeierstrassDivisor P a))
    (hfsub : ∀ j : Fin s,
      f ∉ riemannRochSpace (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P j))) :
    ∃ z : Fˣ, (z : F) = f ∧ Divisor.poles hF z = multipointWeierstrassDivisor P a := by
  have hf0 : f ≠ 0 := fun h0 ↦ hfsub ⟨0, hs_pos⟩ (h0 ▸ Submodule.zero_mem _)
  refine ⟨Units.mk0 f hf0, rfl, WeilDivisor.ext fun Q ↦ ?_⟩
  rw [Divisor.coeff_poles, Units.val_mk0]
  by_cases hQ : ∃ j : Fin s, P j = Q
  · obtain ⟨j, rfl⟩ := hQ
    have hord := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfA (hfsub j)
    rw [coeff_multipointWeierstrassDivisor_apply hPinj] at hord ⊢; omega
  · push Not at hQ
    have hA0 := coeff_multipointWeierstrassDivisor_of_forall_ne a fun j h ↦ hQ j h.symm
    have hbound := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfA Q
    rw [hA0] at hbound ⊢; omega

private theorem mem_multipointWeierstrassSemigroup_iff_forall_exists_notMem
    (hF : IsFunctionField k F) {s : ℕ} (hs : (s : ℕ∞) ≤ ENat.card k) {P : Fin s → Place k F}
    (hPinj : Function.Injective P) (a : Fin s → ℕ) :
    a ∈ multipointWeierstrassSemigroup hF P ↔
      ∀ j : Fin s, ∃ f ∈ riemannRochSpace (multipointWeierstrassDivisor P a),
        f ∉ riemannRochSpace (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P j)) := by
  refine ⟨fun ha j ↦ exists_mem_notMem_sub_ofPoint_of_mem hF hPinj ha j, fun hall ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact Subsingleton.elim a 0 ▸ zero_mem_multipointWeierstrassSemigroup hF P
  · set A := multipointWeierstrassDivisor P a
    let W : Fin s → Submodule k (riemannRochSpace A) := fun j ↦
      (riemannRochSpace (A - WeilDivisor.ofPoint (P j))).submoduleOf (riemannRochSpace A)
    have hW : ∀ j : Fin s, W j ≠ ⊤ := fun j htop ↦ by
      obtain ⟨f, hfA, hfnot⟩ := hall j
      exact hfnot (show (⟨f, hfA⟩ : riemannRochSpace A) ∈ W j from htop ▸ Submodule.mem_top)
    obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_ne_top hs W hW
    obtain ⟨z, -, hz⟩ :=
      poles_eq_multipointWeierstrassDivisor_of_forall_notMem hF hs_pos hPinj v.property hv
    exact ⟨z, hz⟩

private theorem dim_le_dim_sub_ofPoint_add_one (hF : IsFunctionField k F) (D : Divisor k F)
    {Q : Place k F} (hQ : Q.degree = 1) : D.dim ≤ (D - WeilDivisor.ofPoint Q).dim + 1 := by
  have h := finrank_riemannRochSpace_add_ofPoint_le hF (D - WeilDivisor.ofPoint Q) Q
    (finiteDimensional_riemannRochSpace hF _)
  rwa [sub_add_cancel, hQ, ← Divisor.dim_def, ← Divisor.dim_def] at h

/-- **Carvalho–Torres forward implication** (no base-field cardinality assumption): for injective
rational places `P`, every `a ∈ multipointWeierstrassSemigroup hF P` satisfies
`A.dim = (A - P_j).dim + 1` for all `j : Fin s`. -/
theorem dim_multipointWeierstrassDivisor_eq_add_one_of_mem (hF : IsFunctionField k F) {s : ℕ}
    {P : Fin s → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {a : Fin s → ℕ} (ha : a ∈ multipointWeierstrassSemigroup hF P) (j : Fin s) :
    (multipointWeierstrassDivisor P a).dim =
      (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P j)).dim + 1 := by
  obtain ⟨f, hfA, hfnot⟩ := exists_mem_notMem_sub_ofPoint_of_mem hF hPinj ha j
  have hlt := dim_lt_of_mem_notMem hF (sub_le_self _ (WeilDivisor.ofPoint_nonneg (P j))) hfA hfnot
  have hup := dim_le_dim_sub_ofPoint_add_one hF (multipointWeierstrassDivisor P a) (hP j); omega

/-- **Carvalho–Torres dimension characterization**: for injective rational places `P` with
`(s : ℕ∞) ≤ ENat.card k`, `a ∈ multipointWeierstrassSemigroup hF P` iff
`A.dim = (A - P_j).dim + 1` for all `j : Fin s`. -/
theorem mem_multipointWeierstrassSemigroup_iff_dim (hF : IsFunctionField k F) {s : ℕ}
    (hs : (s : ℕ∞) ≤ ENat.card k) {P : Fin s → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (a : Fin s → ℕ) :
    a ∈ multipointWeierstrassSemigroup hF P ↔ ∀ j : Fin s,
      (multipointWeierstrassDivisor P a).dim =
        (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P j)).dim + 1 := by
  refine ⟨dim_multipointWeierstrassDivisor_eq_add_one_of_mem hF hPinj hP, fun hdim ↦ ?_⟩
  rw [mem_multipointWeierstrassSemigroup_iff_forall_exists_notMem hF hs hPinj]
  exact fun j ↦ exists_mem_notMem_of_dim_lt (sub_le_self _ (WeilDivisor.ofPoint_nonneg (P j)))
    (by rw [hdim j]; omega)

/-- **Carvalho–Torres gap characterization**: for injective rational places `P` with
`(s : ℕ∞) ≤ ENat.card k`, `a ∈ multipointWeierstrassGaps hF P` iff `A.dim = (A - P_j).dim` for
some `j : Fin s`. -/
theorem mem_multipointWeierstrassGaps_iff_dim (hF : IsFunctionField k F) {s : ℕ}
    (hs : (s : ℕ∞) ≤ ENat.card k) {P : Fin s → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (a : Fin s → ℕ) :
    a ∈ multipointWeierstrassGaps hF P ↔ ∃ j : Fin s,
      (multipointWeierstrassDivisor P a).dim =
        (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P j)).dim := by
  rw [mem_multipointWeierstrassGaps_iff,
    mem_multipointWeierstrassSemigroup_iff_dim hF hs hPinj hP]; push Not
  refine exists_congr fun j ↦ ?_
  have hmono := Divisor.dim_mono hF (sub_le_self (multipointWeierstrassDivisor P a)
    (WeilDivisor.ofPoint_nonneg (P j)))
  have hup := dim_le_dim_sub_ofPoint_add_one hF (multipointWeierstrassDivisor P a) (hP j); omega

/-- Additive closure of `multipointWeierstrassSemigroup hF P` when `P` is injective and
`(s : ℕ∞) ≤ ENat.card k`. -/
theorem add_mem_multipointWeierstrassSemigroup (hF : IsFunctionField k F) {s : ℕ}
    (hs : (s : ℕ∞) ≤ ENat.card k) {P : Fin s → Place k F} (hPinj : Function.Injective P)
    {a b : Fin s → ℕ} (ha : a ∈ multipointWeierstrassSemigroup hF P)
    (hb : b ∈ multipointWeierstrassSemigroup hF P) :
    a + b ∈ multipointWeierstrassSemigroup hF P := by
  rw [mem_multipointWeierstrassSemigroup_iff_forall_exists_notMem hF hs hPinj]; intro j
  obtain ⟨f, hfA, hfnot⟩ := exists_mem_notMem_sub_ofPoint_of_mem hF hPinj ha j
  obtain ⟨g, hgB, hgnot⟩ := exists_mem_notMem_sub_ofPoint_of_mem hF hPinj hb j
  have hf0 : f ≠ 0 := fun h ↦ hfnot (h ▸ Submodule.zero_mem _)
  have hg0 : g ≠ 0 := fun h ↦ hgnot (h ▸ Submodule.zero_mem _)
  have hford := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfA hfnot
  have hgord := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hgB hgnot
  rw [coeff_multipointWeierstrassDivisor_apply hPinj] at hford hgord
  refine ⟨f * g, multipointWeierstrassDivisor_add P a b ▸ mul_mem_riemannRochSpace_add hfA hgB,
    fun hsub ↦ ?_⟩
  have hbound := (mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hf0 hg0)).mp hsub (P j)
  rw [WeilDivisor.coeff_sub, coeff_multipointWeierstrassDivisor_apply hPinj, Pi.add_apply,
    WeilDivisor.coeff_ofPoint_self, (P j).ord_mul hf0 hg0, hford, hgord] at hbound; omega

/-- Coordinatewise `⊔`-closure of `multipointWeierstrassSemigroup hF P` when `P` is injective and
`(s : ℕ∞) ≤ ENat.card k`. -/
theorem sup_mem_multipointWeierstrassSemigroup (hF : IsFunctionField k F) {s : ℕ}
    (hs : (s : ℕ∞) ≤ ENat.card k) {P : Fin s → Place k F} (hPinj : Function.Injective P)
    {a b : Fin s → ℕ} (ha : a ∈ multipointWeierstrassSemigroup hF P)
    (hb : b ∈ multipointWeierstrassSemigroup hF P) :
    a ⊔ b ∈ multipointWeierstrassSemigroup hF P := by
  rw [mem_multipointWeierstrassSemigroup_iff_forall_exists_notMem hF hs hPinj]; intro j
  have hstep : ∀ {x y : Fin s → ℕ}, x ∈ multipointWeierstrassSemigroup hF P → y j ≤ x j →
      ∃ f ∈ riemannRochSpace (multipointWeierstrassDivisor P (x ⊔ y)),
        f ∉ riemannRochSpace (multipointWeierstrassDivisor P (x ⊔ y) -
          WeilDivisor.ofPoint (P j)) := fun {x y} hx hle ↦ by
    obtain ⟨f, hfX, hfnot⟩ := exists_mem_notMem_sub_ofPoint_of_mem hF hPinj hx j
    have hf0 : f ≠ 0 := fun h ↦ hfnot (h ▸ Submodule.zero_mem _)
    have hford := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfX hfnot
    rw [coeff_multipointWeierstrassDivisor_apply hPinj] at hford
    refine ⟨f, riemannRochSpace_mono (multipointWeierstrassDivisor_mono P le_sup_left) hfX,
      fun hsub ↦ ?_⟩
    have hbound := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hsub (P j)
    rw [WeilDivisor.coeff_sub, coeff_multipointWeierstrassDivisor_apply hPinj, Pi.sup_apply,
      sup_eq_left.mpr hle, WeilDivisor.coeff_ofPoint_self, hford] at hbound; omega
  rcases le_total (b j) (a j) with hle | hle
  · exact hstep ha hle
  · simpa only [sup_comm] using hstep hb hle

/-- Nonempty finite `Finset.sup'` closure of `multipointWeierstrassSemigroup hF P`. -/
theorem sup'_mem_multipointWeierstrassSemigroup {ι : Type*} (hF : IsFunctionField k F) {s : ℕ}
    (hs : (s : ℕ∞) ≤ ENat.card k) {P : Fin s → Place k F} (hPinj : Function.Injective P)
    {I : Finset ι} (hI : I.Nonempty) {u : ι → Fin s → ℕ}
    (hu : ∀ i ∈ I, u i ∈ multipointWeierstrassSemigroup hF P) :
    I.sup' hI u ∈ multipointWeierstrassSemigroup hF P :=
  Finset.sup'_induction hI u
    (fun _ ha _ hb ↦ sup_mem_multipointWeierstrassSemigroup hF hs hPinj ha hb) hu
end Multipoint

section MatthewsAndHomma
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
/-- `IsMinimalInFiber S i a` means `a ∈ S` and no strictly smaller `b ∈ S` has `b i = a i`. -/
def IsMinimalInFiber {s : ℕ} (S : Set (Fin s → ℕ)) (i : Fin s) (a : Fin s → ℕ) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, b i = a i → b ≤ a → b = a

@[grind =] theorem isMinimalInFiber_iff {s : ℕ} {S : Set (Fin s → ℕ)} {i : Fin s}
    {a : Fin s → ℕ} :
    IsMinimalInFiber S i a ↔ a ∈ S ∧ ∀ b ∈ S, b i = a i → b ≤ a → b = a := Iff.rfl

/-- Matthews' core locus `Γ(P₁, …, P_s)`. -/
def multipointGamma (hF : IsFunctionField k F) {s : ℕ} (P : Fin s → Place k F) :
    Set (Fin s → ℕ) :=
  if s ≤ 1 then multipointWeierstrassSemigroup hF P
  else {a | (∀ r, 0 < a r) ∧
    ∃ i : Fin s, IsMinimalInFiber (multipointWeierstrassSemigroup hF P) i a}

theorem multipointGamma_def (hF : IsFunctionField k F) {s : ℕ} (P : Fin s → Place k F) :
    multipointGamma hF P = if s ≤ 1 then multipointWeierstrassSemigroup hF P else
      {a | (∀ r, 0 < a r) ∧
        ∃ i : Fin s, IsMinimalInFiber (multipointWeierstrassSemigroup hF P) i a} := by
  rw [multipointGamma]

/-- For `s ≤ 1`, `multipointGamma hF P = multipointWeierstrassSemigroup hF P`. -/
theorem multipointGamma_of_le_one (hF : IsFunctionField k F) {s : ℕ} (hs : s ≤ 1)
    (P : Fin s → Place k F) : multipointGamma hF P = multipointWeierstrassSemigroup hF P := by
  rw [multipointGamma_def, ite_eq_left hs]

/-- For `2 ≤ s`, membership in `multipointGamma hF P`. -/
theorem mem_multipointGamma_iff_of_two_le (hF : IsFunctionField k F) {s : ℕ} (hs : 2 ≤ s)
    {P : Fin s → Place k F} {a : Fin s → ℕ} :
    a ∈ multipointGamma hF P ↔ (∀ r, 0 < a r) ∧
      ∃ i : Fin s, IsMinimalInFiber (multipointWeierstrassSemigroup hF P) i a := by
  rw [multipointGamma_def, ite_eq_right (by omega : ¬ s ≤ 1)]; rfl

/-- Every element of `multipointGamma hF P` belongs to `multipointWeierstrassSemigroup hF P`. -/
theorem multipointGamma_subset (hF : IsFunctionField k F) {s : ℕ} (P : Fin s → Place k F) :
    multipointGamma hF P ⊆ multipointWeierstrassSemigroup hF P := by
  by_cases hs : s ≤ 1
  · rw [multipointGamma_of_le_one hF hs]
  · intro a ha
    obtain ⟨-, _, hai, -⟩ := (mem_multipointGamma_iff_of_two_le hF (by omega)).mp ha; exact hai

private theorem sub_ofPoint_sub_ofPoint_eq_inf (D : Divisor k F) {Q₁ Q₂ : Place k F}
    (hne : Q₁ ≠ Q₂) : D - WeilDivisor.ofPoint Q₁ - WeilDivisor.ofPoint Q₂ =
      (D - WeilDivisor.ofPoint Q₁) ⊓ (D - WeilDivisor.ofPoint Q₂) :=
  WeilDivisor.ext fun R ↦ by
    rcases eq_or_ne R Q₁ with rfl | hR1
    · simp [WeilDivisor.coeff_ofPoint_of_ne hne]
    · rcases eq_or_ne R Q₂ with rfl | hR2 <;> simp [WeilDivisor.coeff_ofPoint_of_ne, *]

private theorem riemannRochSpace_sub_ofPoint_eq_of_dim_eq (hF : IsFunctionField k F)
    (D : Divisor k F) {Q₁ Q₂ : Place k F} (hne : Q₁ ≠ Q₂)
    (h12 : (D - WeilDivisor.ofPoint Q₂).dim = (D - WeilDivisor.ofPoint Q₁).dim)
    (hinf : (D - WeilDivisor.ofPoint Q₂).dim =
      (D - WeilDivisor.ofPoint Q₁ - WeilDivisor.ofPoint Q₂).dim) :
    riemannRochSpace (D - WeilDivisor.ofPoint Q₂) =
      riemannRochSpace (D - WeilDivisor.ofPoint Q₁) := by
  have : FiniteDimensional k (riemannRochSpace (D - WeilDivisor.ofPoint Q₂)) :=
    finiteDimensional_riemannRochSpace hF _
  have : FiniteDimensional k (riemannRochSpace (D - WeilDivisor.ofPoint Q₁)) :=
    finiteDimensional_riemannRochSpace hF _
  have hle : riemannRochSpace (D - WeilDivisor.ofPoint Q₂) ≤
      riemannRochSpace (D - WeilDivisor.ofPoint Q₁) := inf_eq_right.mp <|
    Submodule.eq_of_le_of_finrank_eq inf_le_right <| by
      rw [← riemannRochSpace_inf, ← sub_ofPoint_sub_ofPoint_eq_inf D hne, ← Divisor.dim_def,
        ← Divisor.dim_def, hinf.symm]
  exact Submodule.eq_of_le_of_finrank_eq hle (by rwa [← Divisor.dim_def, ← Divisor.dim_def])

private theorem isMinimalInFiber_multipointWeierstrassSemigroup_iff_dim
    (hF : IsFunctionField k F) {s : ℕ} {P : Fin s → Place k F} (hPinj : Function.Injective P)
    {a : Fin s → ℕ} (hpos : ∀ r, 0 < a r) (i : Fin s) :
    IsMinimalInFiber (multipointWeierstrassSemigroup hF P) i a ↔
      a ∈ multipointWeierstrassSemigroup hF P ∧ ∀ j : Fin s, j ≠ i →
        (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P j)).dim =
          (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P i) -
            WeilDivisor.ofPoint (P j)).dim := by
  set A := multipointWeierstrassDivisor P a; rw [isMinimalInFiber_iff]
  refine and_congr_right fun ha ↦ ⟨fun hmin j hji ↦ ?_, fun hdim b hb hbi hba ↦ ?_⟩
  · have hle_div : A - WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint (P j) ≤
        A - WeilDivisor.ofPoint (P j) := by
      rw [sub_right_comm]; exact sub_le_self _ (WeilDivisor.ofPoint_nonneg (P i))
    by_contra hne
    obtain ⟨f, hfPj, hfnot⟩ := exists_mem_notMem_of_dim_lt hle_div
      (by have hm := Divisor.dim_mono hF hle_div; omega)
    have hf0 : f ≠ 0 := fun h0 ↦ hfnot (h0 ▸ Submodule.zero_mem _)
    let z : Fˣ := Units.mk0 f hf0
    have hAj_nonneg : 0 ≤ A - WeilDivisor.ofPoint (P j) := by
      rw [← multipointWeierstrassDivisor_zero P]
      exact (multipointWeierstrassDivisor_le_sub_ofPoint_iff hPinj).mpr
        ⟨fun _ ↦ Nat.zero_le _, hpos j⟩
    have hpoles_le_Aj := (poles_le_iff_mem_riemannRochSpace hF hAj_nonneg z).mpr hfPj
    let b : Fin s → ℕ := fun r ↦ ((Divisor.poles hF z).coeff (P r)).toNat
    have hb_cast : ∀ r : Fin s, (b r : ℤ) = (Divisor.poles hF z).coeff (P r) := fun r ↦
      Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg (Divisor.poles_nonneg hF z) (P r))
    have hpoles_eq : Divisor.poles hF z = multipointWeierstrassDivisor P b :=
      WeilDivisor.ext fun Q ↦ by
        by_cases hQ : ∃ r : Fin s, P r = Q
        · obtain ⟨r, rfl⟩ := hQ; rw [coeff_multipointWeierstrassDivisor_apply hPinj, hb_cast]
        · push Not at hQ; have hneQ : ∀ r : Fin s, Q ≠ P r := fun r h ↦ hQ r h.symm
          rw [coeff_multipointWeierstrassDivisor_of_forall_ne b hneQ]
          have hle0 : (Divisor.poles hF z).coeff Q ≤ 0 :=
            (WeilDivisor.coeff_le_coeff hpoles_le_Aj Q).trans_eq <| by
              simp [A, coeff_multipointWeierstrassDivisor_of_forall_ne _ hneQ,
                WeilDivisor.coeff_ofPoint_of_ne (hneQ j)]
          exact le_antisymm hle0 (WeilDivisor.coeff_nonneg (Divisor.poles_nonneg hF z) Q)
    obtain ⟨hba, hbj_lt⟩ := (multipointWeierstrassDivisor_le_sub_ofPoint_iff hPinj).mp
      (hpoles_eq ▸ hpoles_le_Aj)
    have hfnot' :
        f ∉ riemannRochSpace (A - WeilDivisor.ofPoint (P j) - WeilDivisor.ofPoint (P i)) :=
      by rwa [sub_right_comm]
    have hord_i := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hfPj hfnot'
    rw [WeilDivisor.coeff_sub, coeff_multipointWeierstrassDivisor_apply hPinj,
      WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm), sub_zero] at hord_i
    have hbi : b i = a i := (Nat.cast_inj (R := ℤ)).mp <| by
      rw [hb_cast i, Divisor.coeff_poles, Units.val_mk0, hord_i]; omega
    exact hbj_lt.ne (congrFun (hmin b ⟨z, hpoles_eq⟩ hbi hba) j)
  · by_contra hne
    obtain ⟨j, hbj_ne⟩ : ∃ j : Fin s, b j ≠ a j := Function.ne_iff.mp hne
    have hji : j ≠ i := fun h ↦ hbj_ne (h ▸ hbi)
    obtain ⟨z, hz⟩ := hb
    have hB_le := (multipointWeierstrassDivisor_le_sub_ofPoint_iff hPinj).mpr
      ⟨hba, lt_of_le_of_ne (hba j) hbj_ne⟩
    have hzPj := riemannRochSpace_mono hB_le (hz ▸ mem_riemannRochSpace_poles hF z)
    have hznot : (z : F) ∉
        riemannRochSpace (A - WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint (P j)) :=
      fun hsub ↦ by
      have hPi := congrArg (·.coeff (P i)) hz
      rw [Divisor.coeff_poles, coeff_multipointWeierstrassDivisor_apply hPinj, hbi] at hPi
      have hipos := hpos i
      have hbound := (mem_riemannRochSpace_iff_neg_le_ord z.ne_zero).mp hsub (P i)
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
        coeff_multipointWeierstrassDivisor_apply hPinj, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm), sub_zero] at hbound; omega
    have hle_div : A - WeilDivisor.ofPoint (P i) - WeilDivisor.ofPoint (P j) ≤
        A - WeilDivisor.ofPoint (P j) := by
      rw [sub_right_comm]; exact sub_le_self _ (WeilDivisor.ofPoint_nonneg (P i))
    exact (dim_lt_of_mem_notMem hF hle_div hzPj hznot).ne (hdim j hji).symm

private theorem isMinimalInFiber_iff_forall_riemannRochSpace_eq (hF : IsFunctionField k F) {s : ℕ}
    {P : Fin s → Place k F} (hPinj : Function.Injective P) (hP : ∀ r, (P r).degree = 1)
    {a : Fin s → ℕ} (ha : a ∈ multipointWeierstrassSemigroup hF P) (hpos : ∀ r, 0 < a r)
    (i : Fin s) :
    IsMinimalInFiber (multipointWeierstrassSemigroup hF P) i a ↔ ∀ j : Fin s,
      riemannRochSpace (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P j)) =
        riemannRochSpace (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P i)) := by
  rw [isMinimalInFiber_multipointWeierstrassSemigroup_iff_dim hF hPinj hpos i, and_iff_right ha]
  have hdim_all := dim_multipointWeierstrassDivisor_eq_add_one_of_mem hF hPinj hP ha
  refine ⟨fun hdim j ↦ ?_, fun heq j hji ↦ ?_⟩
  · rcases eq_or_ne j i with rfl | hji
    · rfl
    · exact riemannRochSpace_sub_ofPoint_eq_of_dim_eq hF _ (hPinj.ne hji.symm)
        (by have hi := hdim_all i; have hj := hdim_all j; omega) (hdim j hji)
  · rw [sub_ofPoint_sub_ofPoint_eq_inf _ (hPinj.ne hji.symm), Divisor.dim_def, Divisor.dim_def,
      riemannRochSpace_inf, heq j, inf_idem]

/-- **Matthews' fiber-minimality equivalence**: for `1 ≤ s` and injective rational places `P`,
a strictly positive tuple `a : Fin s → ℕ` is minimal in the `i`-th fiber of `H(P)` for *some* `i`
iff it is minimal in the `i`-th fiber for *every* `i`. -/
theorem exists_isMinimalInFiber_iff_forall (hF : IsFunctionField k F) {s : ℕ} (hs : 1 ≤ s)
    {P : Fin s → Place k F} (hPinj : Function.Injective P) (hP : ∀ r, (P r).degree = 1)
    {a : Fin s → ℕ} (hpos : ∀ r, 0 < a r) :
    (∃ i : Fin s, IsMinimalInFiber (multipointWeierstrassSemigroup hF P) i a) ↔
      ∀ i : Fin s, IsMinimalInFiber (multipointWeierstrassSemigroup hF P) i a := by
  refine ⟨?_, fun hall ↦ ⟨⟨0, hs⟩, hall ⟨0, hs⟩⟩⟩; rintro ⟨i₀, hi₀⟩
  have heq₀ := (isMinimalInFiber_iff_forall_riemannRochSpace_eq hF hPinj hP hi₀.1 hpos i₀).mp hi₀
  exact fun i ↦ (isMinimalInFiber_iff_forall_riemannRochSpace_eq hF hPinj hP hi₀.1 hpos i).mpr
    fun j ↦ (heq₀ j).trans (heq₀ i).symm

/-- **Castellanos–Tizziotti dimension characterization of `multipointGamma`** (unconditional on
`|k|`): for `2 ≤ s` and injective rational places `P`, `a ∈ multipointGamma hF P` iff
`∀ r, 0 < a r` and for all `i ≠ j`, `A.dim = (A - P_i).dim + 1 ∧ A.dim = (A - P_i - P_j).dim + 1`.
-/
theorem mem_multipointGamma_iff_dim (hF : IsFunctionField k F) {s : ℕ} (hs : 2 ≤ s)
    {P : Fin s → Place k F} (hPinj : Function.Injective P) (hP : ∀ r, (P r).degree = 1)
    (a : Fin s → ℕ) :
    a ∈ multipointGamma hF P ↔ (∀ r, 0 < a r) ∧ ∀ i j : Fin s, i ≠ j →
      (multipointWeierstrassDivisor P a).dim =
        (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P i)).dim + 1 ∧
      (multipointWeierstrassDivisor P a).dim =
        (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P i) -
          WeilDivisor.ofPoint (P j)).dim + 1 := by
  rw [mem_multipointGamma_iff_of_two_le hF hs]
  refine and_congr_right fun hpos ↦ ⟨fun hex i j hij ↦ ?_, fun hdim ↦ ?_⟩
  · have hj_min := (exists_isMinimalInFiber_iff_forall hF (by omega) hPinj hP hpos).mp hex j
    have hi1 := dim_multipointWeierstrassDivisor_eq_add_one_of_mem hF hPinj hP hj_min.1 i
    have hj1 := dim_multipointWeierstrassDivisor_eq_add_one_of_mem hF hPinj hP hj_min.1 j
    have h2 :=
      ((isMinimalInFiber_multipointWeierstrassSemigroup_iff_dim hF hPinj hpos j).mp hj_min).2 i hij
    rw [sub_right_comm] at h2; exact ⟨hi1, by omega⟩
  · set A := multipointWeierstrassDivisor P a
    let i₀ : Fin s := ⟨0, by omega⟩; let i₁ : Fin s := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    have hdim_i₀ : A.dim = (A - WeilDivisor.ofPoint (P i₀)).dim + 1 := (hdim i₀ i₁ hi₀₁).1
    have heq_sub : ∀ j : Fin s, riemannRochSpace (A - WeilDivisor.ofPoint (P j)) =
        riemannRochSpace (A - WeilDivisor.ofPoint (P i₀)) := fun j ↦ by
      rcases eq_or_ne j i₀ with rfl | hji₀
      · rfl
      · obtain ⟨_, hdij⟩ := hdim i₀ j hji₀.symm; obtain ⟨hdj', _⟩ := hdim j i₀ hji₀
        exact riemannRochSpace_sub_ofPoint_eq_of_dim_eq hF A (hPinj.ne hji₀.symm)
          (by omega) (by omega)
    obtain ⟨f, hfA, hfnot₀⟩ := exists_mem_notMem_of_dim_lt
      (sub_le_self A (WeilDivisor.ofPoint_nonneg (P i₀))) (by omega)
    obtain ⟨z, -, hz⟩ := poles_eq_multipointWeierstrassDivisor_of_forall_notMem hF (by omega) hPinj
      hfA fun j hj ↦ hfnot₀ (heq_sub j ▸ hj)
    exact ⟨i₀, (isMinimalInFiber_iff_forall_riemannRochSpace_eq hF hPinj hP ⟨z, hz⟩ hpos i₀).mpr
      heq_sub⟩

/-- Dimension characterization of `multipointGamma` for `a ∈ multipointWeierstrassSemigroup hF P`.
-/
theorem mem_multipointGamma_iff_dim_of_mem (hF : IsFunctionField k F) {s : ℕ} (hs : 2 ≤ s)
    {P : Fin s → Place k F} (hPinj : Function.Injective P) (hP : ∀ r, (P r).degree = 1)
    {a : Fin s → ℕ} (ha : a ∈ multipointWeierstrassSemigroup hF P) :
    a ∈ multipointGamma hF P ↔ (∀ r, 0 < a r) ∧ ∀ i j : Fin s, i ≠ j →
      (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P i)).dim =
        (multipointWeierstrassDivisor P a - WeilDivisor.ofPoint (P i) -
          WeilDivisor.ofPoint (P j)).dim := by
  rw [mem_multipointGamma_iff_dim hF hs hPinj hP]
  refine and_congr_right fun _ ↦ forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  have h1 := dim_multipointWeierstrassDivisor_eq_add_one_of_mem hF hPinj hP ha i; omega

/-- **Matthews' gap-coordinate lemma**: for `2 ≤ s` and injective rational places `P`, every
coordinate `a r` of `a ∈ multipointGamma hF P` is a Weierstrass gap at `P r`. -/
theorem isGap_of_mem_multipointGamma (hF : IsFunctionField k F) {s : ℕ} (hs : 2 ≤ s)
    {P : Fin s → Place k F} (hPinj : Function.Injective P) (hP : ∀ r, (P r).degree = 1)
    {a : Fin s → ℕ} (ha : a ∈ multipointGamma hF P) (r : Fin s) : (P r).IsGap (a r) := by
  classical
  obtain ⟨hpos, hex⟩ := (mem_multipointGamma_iff_of_two_le hF hs).mp ha
  have hr_min := (exists_isMinimalInFiber_iff_forall hF (by omega) hPinj hP hpos).mp hex r
  rw [(P r).isGap_iff_not_isPoleNumber, (P r).isPoleNumber_iff_exists_poles_eq hF]; rintro ⟨z, hz⟩
  let b : Fin s → ℕ := Pi.single r (a r)
  have hb_div : multipointWeierstrassDivisor P b = (a r : ℤ) • WeilDivisor.ofPoint (P r) := by
    rw [multipointWeierstrassDivisor_def, Finset.sum_eq_single r]
    · simp [b]
    · intro j _ hjr; simp [b, Pi.single_eq_of_ne hjr]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  have hba : b ≤ a := fun j ↦ by rcases eq_or_ne j r with rfl | hjr <;> simp [b, *]
  have hbeq : b = a := hr_min.2 b ⟨z, hz.trans hb_div.symm⟩ (by simp [b]) hba
  obtain ⟨j, hjr⟩ : ∃ j : Fin s, j ≠ r := by
    by_cases hr0 : r.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hr0 (congrArg Fin.val h).symm⟩
  exact (hpos j).ne' (by simpa [b, Pi.single_eq_of_ne hjr] using (congrFun hbeq j).symm)

private theorem exists_mem_multipointWeierstrassSemigroup_pair_of_isGap
    (hF : IsFunctionField k F) {P₁ P₂ : Place k F} (hP₁₂ : P₁ ≠ P₂)
    (hP₁ : P₁.degree = 1) (hP₂ : P₂.degree = 1) {x : ℕ} (hx : P₁.IsGap x) :
    ∃ y : ℕ, ![x, y] ∈ multipointWeierstrassSemigroup hF ![P₁, P₂] := by
  have hex := P₁.isIntegrallyClosedIn_of_degree_eq_one hP₁
  have hxpos : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ P₁.not_isGap_zero (h0 ▸ hx)
  have hPdeg : ∀ i : Fin 2, (![P₁, P₂] i).degree = 1 := fun i ↦ by fin_cases i <;> assumption
  refine ⟨2 * genus k F, (mem_multipointWeierstrassSemigroup_iff_dim hF (two_le_enat_card k)
    (fin_two_injective_of_ne hP₁₂) hPdeg ![x, 2 * genus k F]).mpr fun j ↦ ?_⟩
  set A := multipointWeierstrassDivisor ![P₁, P₂] ![x, 2 * genus k F]
  have hA_deg : A.degree = (x : ℤ) + 2 * (genus k F : ℤ) := by
    rw [degree_multipointWeierstrassDivisor hPdeg, Fin.sum_univ_two]; simp
  have hdimA := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := A) (by omega)
  have hsub_deg : (A - WeilDivisor.ofPoint (![P₁, P₂] j)).degree = A.degree - 1 := by
    rw [Divisor.degree_sub, Divisor.degree_ofPoint, hPdeg j, Nat.cast_one]
  have hdimSub := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := A - WeilDivisor.ofPoint (![P₁, P₂] j)) (by omega)
  omega

/-- **Homma's gap bijection (first coordinate)**: for distinct rational places `P₁ ≠ P₂`,
projection `a ↦ a 0` maps `multipointGamma hF ![P₁, P₂]` bijectively onto `{x : ℕ | P₁.IsGap x}`.
-/
theorem bijOn_eval_zero_multipointGamma_pair (hF : IsFunctionField k F) {P₁ P₂ : Place k F}
    (hP₁₂ : P₁ ≠ P₂) (hP₁ : P₁.degree = 1) (hP₂ : P₂.degree = 1) :
    Set.BijOn (fun a : Fin 2 → ℕ ↦ a 0) (multipointGamma hF ![P₁, P₂]) {x : ℕ | P₁.IsGap x} := by
  classical
  have hPinj := fin_two_injective_of_ne hP₁₂
  have hPdeg : ∀ i : Fin 2, (![P₁, P₂] i).degree = 1 := fun i ↦ by fin_cases i <;> assumption
  refine ⟨fun a ha ↦ isGap_of_mem_multipointGamma hF (by decide) hPinj hPdeg ha 0, ?_, ?_⟩
  · intro a ha b hb hab0; rw [mem_multipointGamma_iff_of_two_le hF (by decide)] at ha hb
    have ha0 := (exists_isMinimalInFiber_iff_forall hF (by decide) hPinj hPdeg ha.1).mp ha.2 0
    have hb0 := (exists_isMinimalInFiber_iff_forall hF (by decide) hPinj hPdeg hb.1).mp hb.2 0
    rcases le_total (a 1) (b 1) with hle | hle
    · exact hb0.2 a ha0.1 hab0 fun i ↦ by fin_cases i <;> simp [hab0, hle]
    · exact (ha0.2 b hb0.1 hab0.symm fun i ↦ by fin_cases i <;> simp [hab0, hle]).symm
  · intro x hx; have hx' : P₁.IsGap x := hx
    have hex_y := exists_mem_multipointWeierstrassSemigroup_pair_of_isGap hF hP₁₂ hP₁ hP₂ hx'
    let y := Nat.find hex_y
    have hy_mem : ![x, y] ∈ multipointWeierstrassSemigroup hF ![P₁, P₂] := Nat.find_spec hex_y
    have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ P₁.not_isGap_zero (h0 ▸ hx')
    have hy_pos : 0 < y := Nat.pos_of_ne_zero fun hy0 ↦ by
      obtain ⟨z, hz⟩ : ![x, 0] ∈ multipointWeierstrassSemigroup hF ![P₁, P₂] := by
        simpa only [hy0] using hy_mem
      rw [multipointWeierstrassDivisor_def, Fin.sum_univ_two] at hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_smul,
        add_zero] at hz
      exact (P₁.isGap_iff_not_isPoleNumber x).mp hx'
        ((P₁.isPoleNumber_iff_exists_poles_eq hF x).mpr ⟨z, hz⟩)
    refine ⟨![x, y], (mem_multipointGamma_iff_of_two_le hF (by decide)).mpr ⟨?_, 0, hy_mem, ?_⟩,
      rfl⟩
    · intro r; fin_cases r <;> assumption
    · intro b hb hb0 hble
      have hb_eta : b = ![x, b 1] := by ext i; fin_cases i <;> simp [hb0]
      have hyle : y ≤ b 1 := Nat.find_min' hex_y (hb_eta ▸ hb)
      have hb1_le : b 1 ≤ y := hble 1; ext i; fin_cases i <;> [exact hb0; (dsimp; omega)]

/-- **Homma's gap bijection (second coordinate)**: for distinct rational places `P₁ ≠ P₂`,
projection `a ↦ a 1` maps `multipointGamma hF ![P₁, P₂]` bijectively onto `{y : ℕ | P₂.IsGap y}`.
-/
theorem bijOn_eval_one_multipointGamma_pair (hF : IsFunctionField k F) {P₁ P₂ : Place k F}
    (hP₁₂ : P₁ ≠ P₂) (hP₁ : P₁.degree = 1) (hP₂ : P₂.degree = 1) :
    Set.BijOn (fun a : Fin 2 → ℕ ↦ a 1) (multipointGamma hF ![P₁, P₂]) {y : ℕ | P₂.IsGap y} := by
  have hPdeg₁₂ : ∀ i : Fin 2, (![P₁, P₂] i).degree = 1 := fun i ↦ by fin_cases i <;> assumption
  have hPdeg₂₁ : ∀ i : Fin 2, (![P₂, P₁] i).degree = 1 := fun i ↦ by fin_cases i <;> assumption
  let σ : (Fin 2 → ℕ) ≃ (Fin 2 → ℕ) :=
    { toFun := fun a ↦ ![a 1, a 0], invFun := fun a ↦ ![a 1, a 0]
      left_inv := fun a ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun a ↦ by ext i; fin_cases i <;> rfl }
  have hdiv : ∀ a : Fin 2 → ℕ, multipointWeierstrassDivisor ![P₂, P₁] (σ a) =
      multipointWeierstrassDivisor ![P₁, P₂] a := fun a ↦ by
    simp only [multipointWeierstrassDivisor_def, Fin.sum_univ_two, σ]; simpa using add_comm _ _
  have hGamma : σ '' multipointGamma hF ![P₁, P₂] = multipointGamma hF ![P₂, P₁] := by
    ext b; obtain ⟨a, rfl⟩ := σ.surjective b
    simp only [Set.mem_image, σ.injective.eq_iff, exists_eq_right]
    rw [mem_multipointGamma_iff_dim hF (by decide) (fin_two_injective_of_ne hP₁₂.symm) hPdeg₂₁,
      mem_multipointGamma_iff_dim hF (by decide) (fin_two_injective_of_ne hP₁₂) hPdeg₁₂, hdiv a]
    refine ⟨fun ⟨hp, hd⟩ ↦ ⟨fun r ↦ by fin_cases r <;> [exact hp 1; exact hp 0], fun i j hij ↦ ?_⟩,
      fun ⟨hp, hd⟩ ↦ ⟨fun r ↦ by fin_cases r <;> [exact hp 1; exact hp 0], fun i j hij ↦ ?_⟩⟩ <;>
      (have hswap := hd (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) ((Equiv.swap 0 1).injective.ne hij)
       fin_cases i <;> fin_cases j <;> simp_all)
  have hbij0 := bijOn_eval_zero_multipointGamma_pair hF hP₁₂.symm hP₂ hP₁
  rw [← hGamma] at hbij0; exact hbij0.comp (σ.bijOn_image (s := multipointGamma hF ![P₁, P₂]))

/-- **Homma's bijection criterion**: if `P₁ ≠ P₂` are rational places and `Γ : Set (Fin 2 → ℕ)`
satisfies `Γ ⊆ {a ∈ H(P₁, P₂) | P₁.IsGap (a 0) ∧ P₂.IsGap (a 1)}`, projects bijectively onto
`{x | P₁.IsGap x}` in coordinate `0`, and is injective in coordinate `1`, then
`Γ = multipointGamma hF ![P₁, P₂]`. -/
theorem eq_multipointGamma_pair_of_bijOn (hF : IsFunctionField k F) {P₁ P₂ : Place k F}
    (hP₁₂ : P₁ ≠ P₂) (hP₁ : P₁.degree = 1) (hP₂ : P₂.degree = 1) {Γ : Set (Fin 2 → ℕ)}
    (hsub : Γ ⊆ {a ∈ multipointWeierstrassSemigroup hF ![P₁, P₂] |
      P₁.IsGap (a 0) ∧ P₂.IsGap (a 1)})
    (hbij₀ : Set.BijOn (fun a : Fin 2 → ℕ ↦ a 0) Γ {x : ℕ | P₁.IsGap x})
    (hinj₁ : Set.InjOn (fun a : Fin 2 → ℕ ↦ a 1) Γ) :
    Γ = multipointGamma hF ![P₁, P₂] := by
  classical
  have hex := P₁.isIntegrallyClosedIn_of_degree_eq_one hP₁
  have hPinj := fin_two_injective_of_ne hP₁₂
  have hPdeg : ∀ i : Fin 2, (![P₁, P₂] i).degree = 1 := fun i ↦ by fin_cases i <;> assumption
  have hg₁_set : (P₁.weierstrassGaps : Set ℕ) = {x : ℕ | P₁.IsGap x} :=
    Set.ext (P₁.mem_weierstrassGaps_iff_isGap hF hex)
  have hg₂_set : (P₂.weierstrassGaps : Set ℕ) = {y : ℕ | P₂.IsGap y} :=
    Set.ext (P₂.mem_weierstrassGaps_iff_isGap hF hex)
  have hbijG₀ : Set.BijOn (fun a : Fin 2 → ℕ ↦ a 0) (multipointGamma hF ![P₁, P₂])
      (P₁.weierstrassGaps : Set ℕ) :=
    hg₁_set.symm ▸ bijOn_eval_zero_multipointGamma_pair hF hP₁₂ hP₁ hP₂
  have hbijG₁ : Set.BijOn (fun a : Fin 2 → ℕ ↦ a 1) (multipointGamma hF ![P₁, P₂])
      (P₂.weierstrassGaps : Set ℕ) :=
    hg₂_set.symm ▸ bijOn_eval_one_multipointGamma_pair hF hP₁₂ hP₁ hP₂
  have hbij₀' : Set.BijOn (fun a : Fin 2 → ℕ ↦ a 0) Γ (P₁.weierstrassGaps : Set ℕ) :=
    hg₁_set.symm ▸ hbij₀
  let eG := hbijG₀.equiv; let eΓ := hbij₀'.equiv
  have hle_coord : ∀ x : P₁.weierstrassGaps, (eG.symm x).val 1 ≤ (eΓ.symm x).val 1 := fun x ↦ by
    have hu_mem := (eG.symm x).property; have hv_mem := (hsub (eΓ.symm x).property).1
    have hu0 : (eG.symm x).val 0 = x.val := congrArg Subtype.val (eG.apply_symm_apply x)
    have hv0 : (eΓ.symm x).val 0 = x.val := congrArg Subtype.val (eΓ.apply_symm_apply x)
    rw [mem_multipointGamma_iff_of_two_le hF (by decide)] at hu_mem
    have hmin0 :=
      (exists_isMinimalInFiber_iff_forall hF (by decide) hPinj hPdeg hu_mem.1).mp hu_mem.2 0
    by_contra hlt
    have hle_vec : (eΓ.symm x).val ≤ (eG.symm x).val := fun i ↦ by
      fin_cases i <;> [simp [hv0, hu0]; (dsimp; omega)]
    have h1 := congrFun (hmin0.2 (eΓ.symm x).val hv_mem (hv0.trans hu0.symm) hle_vec) 1; omega
  have hmaps₁ : Set.MapsTo (fun a : Fin 2 → ℕ ↦ a 1) Γ (P₂.weierstrassGaps : Set ℕ) :=
    fun a ha ↦ hg₂_set.symm ▸ (hsub ha).2.2
  have hbij₁ : Set.BijOn (fun a : Fin 2 → ℕ ↦ a 1) Γ (P₂.weierstrassGaps : Set ℕ) := by
    have hcard_eq : ((fun a : Fin 2 → ℕ ↦ a 1) '' Γ).ncard =
        (P₂.weierstrassGaps : Set ℕ).ncard := by
      rw [hinj₁.ncard_image, ← hbij₀'.injOn.ncard_image, hbij₀'.image_eq, Set.ncard_coe_finset,
        Set.ncard_coe_finset, P₁.card_weierstrassGaps hF hP₁, P₂.card_weierstrassGaps hF hP₂]
    exact ⟨hmaps₁, hinj₁, (Set.eq_of_subset_of_ncard_le hmaps₁.image_subset hcard_eq.ge
      P₂.weierstrassGaps.finite_toSet).symm.subset⟩
  have hsum_G : ∑ x : P₁.weierstrassGaps, (eG.symm x).val 1 = ∑ y ∈ P₂.weierstrassGaps, y := by
    rw [← Finset.sum_attach P₂.weierstrassGaps]
    exact Fintype.sum_equiv (eG.symm.trans hbijG₁.equiv) _ (fun y ↦ (y : ℕ)) fun _ ↦ rfl
  have hsum_Γ : ∑ x : P₁.weierstrassGaps, (eΓ.symm x).val 1 = ∑ y ∈ P₂.weierstrassGaps, y := by
    rw [← Finset.sum_attach P₂.weierstrassGaps]
    exact Fintype.sum_equiv (eΓ.symm.trans hbij₁.equiv) _ (fun y ↦ (y : ℕ)) fun _ ↦ rfl
  have hall_eq : ∀ x : P₁.weierstrassGaps, (eG.symm x).val = (eΓ.symm x).val := fun x ↦ by
    have h1 := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun z _ ↦ hle_coord z)).mp
      (hsum_G.trans hsum_Γ.symm) x (Finset.mem_univ x)
    have hu0 : (eG.symm x).val 0 = x.val := congrArg Subtype.val (eG.apply_symm_apply x)
    have hv0 : (eΓ.symm x).val 0 = x.val := congrArg Subtype.val (eΓ.apply_symm_apply x)
    ext i; fin_cases i <;> [exact hu0.trans hv0.symm; exact h1]
  ext a; refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · let x₀ : P₁.weierstrassGaps := ⟨a 0, hbij₀'.1 ha⟩
    have ha_eq : (eΓ.symm x₀).val = a := congrArg Subtype.val (eΓ.symm_apply_apply ⟨a, ha⟩)
    rw [← ha_eq, ← hall_eq x₀]; exact (eG.symm x₀).property
  · let x₀ : P₁.weierstrassGaps := ⟨a 0, hbijG₀.1 ha⟩
    have ha_eq : (eG.symm x₀).val = a := congrArg Subtype.val (eG.symm_apply_apply ⟨a, ha⟩)
    rw [← ha_eq, hall_eq x₀]; exact (eΓ.symm x₀).property

/-- **Homma's permutation-indexed criterion**: if `α, β : Fin g → ℕ` injectively list the gaps of
distinct rational places `P₁ ≠ P₂` (`g = genus k F`) and `τ : Equiv.Perm (Fin g)` satisfies
`∀ i, ![α i, β (τ i)] ∈ multipointWeierstrassSemigroup hF ![P₁, P₂]`, then
`Set.range (fun i ↦ ![α i, β (τ i)]) = multipointGamma hF ![P₁, P₂]`. -/
theorem eq_multipointGamma_pair_of_perm (hF : IsFunctionField k F) {P₁ P₂ : Place k F}
    (hP₁₂ : P₁ ≠ P₂) (hP₁ : P₁.degree = 1) (hP₂ : P₂.degree = 1) {g : ℕ}
    (hg : g = genus k F) {α β : Fin g → ℕ} (hα_inj : Function.Injective α)
    (hα_gap : ∀ i, P₁.IsGap (α i)) (hβ_inj : Function.Injective β)
    (hβ_gap : ∀ i, P₂.IsGap (β i)) (τ : Equiv.Perm (Fin g))
    (hmem : ∀ i : Fin g, ![α i, β (τ i)] ∈ multipointWeierstrassSemigroup hF ![P₁, P₂]) :
    Set.range (fun i : Fin g ↦ ![α i, β (τ i)]) = multipointGamma hF ![P₁, P₂] := by
  have hex := P₁.isIntegrallyClosedIn_of_degree_eq_one hP₁
  have hg₁_eq : Set.range α = {x : ℕ | P₁.IsGap x} := by
    have hsub : Set.range α ⊆ (P₁.weierstrassGaps : Set ℕ) := by
      rintro _ ⟨i, rfl⟩; exact (P₁.mem_weierstrassGaps_iff_isGap hF hex (α i)).mpr (hα_gap i)
    have hcard : (Set.range α).ncard = (P₁.weierstrassGaps : Set ℕ).ncard := by
      rw [Set.ncard_range_of_injective hα_inj, Nat.card_fin, Set.ncard_coe_finset,
        P₁.card_weierstrassGaps hF hP₁, hg]
    have heq := Set.eq_of_subset_of_ncard_le hsub hcard.ge P₁.weierstrassGaps.finite_toSet
    ext x; simpa [P₁.mem_weierstrassGaps_iff_isGap hF hex] using Set.ext_iff.mp heq x
  refine eq_multipointGamma_pair_of_bijOn hF hP₁₂ hP₁ hP₂
    (by rintro _ ⟨i, rfl⟩; exact ⟨hmem i, hα_gap i, hβ_gap (τ i)⟩) ?_
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; rw [τ.injective (hβ_inj (hij : β (τ i) = β (τ j)))])
  refine ⟨by rintro _ ⟨i, rfl⟩; exact hα_gap i,
    by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; rw [hα_inj (hij : α i = α j)], ?_⟩
  rw [← hg₁_eq]; rintro _ ⟨i, rfl⟩; exact ⟨![α i, β (τ i)], ⟨i, rfl⟩, rfl⟩

/-- Extend `a : Fin t → ℕ` along `e : Fin t ↪o Fin s` by `0` outside `Set.range e`. -/
noncomputable def tupleExtend {t s : ℕ} (e : Fin t ↪o Fin s) (a : Fin t → ℕ) (j : Fin s) : ℕ :=
  if h : ∃ k : Fin t, e k = j then a h.choose else 0

theorem tupleExtend_def {t s : ℕ} (e : Fin t ↪o Fin s) (a : Fin t → ℕ) (j : Fin s) :
    tupleExtend e a j = if h : ∃ k : Fin t, e k = j then a h.choose else 0 := by rw [tupleExtend]

@[simp, grind =] theorem tupleExtend_apply_embedding {t s : ℕ} (e : Fin t ↪o Fin s)
    (a : Fin t → ℕ) (k : Fin t) : tupleExtend e a (e k) = a k := by
  have hex : ∃ k' : Fin t, e k' = e k := ⟨k, rfl⟩
  rw [tupleExtend_def, dite_eq_left hex]; exact congrArg a (e.injective hex.choose_spec)

/-- Outside `Set.range e`, `tupleExtend e a` evaluates to `0`. -/
theorem tupleExtend_apply_of_forall_ne {t s : ℕ} (e : Fin t ↪o Fin s) (a : Fin t → ℕ) {j : Fin s}
    (hj : ∀ k : Fin t, j ≠ e k) : tupleExtend e a j = 0 := by
  rw [tupleExtend_def, dite_eq_right (fun ⟨k, hk⟩ ↦ hj k hk.symm)]

/-- Restrict `a : Fin s → ℕ` along `e : Fin t ↪o Fin s` via `a ∘ e`. -/
def tupleRestrict {t s : ℕ} (e : Fin t ↪o Fin s) (a : Fin s → ℕ) : Fin t → ℕ := a ∘ e

theorem tupleRestrict_def {t s : ℕ} (e : Fin t ↪o Fin s) (a : Fin s → ℕ) :
    tupleRestrict e a = a ∘ e := by rw [tupleRestrict]

@[simp, grind =] theorem tupleRestrict_apply {t s : ℕ} (e : Fin t ↪o Fin s) (a : Fin s → ℕ)
    (k : Fin t) : tupleRestrict e a k = a (e k) := by rw [tupleRestrict]; rfl

@[simp, grind =] theorem tupleRestrict_tupleExtend {t s : ℕ} (e : Fin t ↪o Fin s)
    (a : Fin t → ℕ) : tupleRestrict e (tupleExtend e a) = a := by ext k; simp

private theorem tupleExtend_mem_multipointWeierstrassSemigroup_iff (hF : IsFunctionField k F)
    {t s : ℕ} (P : Fin s → Place k F) (e : Fin t ↪o Fin s) (v : Fin t → ℕ) :
    tupleExtend e v ∈ multipointWeierstrassSemigroup hF P ↔
      v ∈ multipointWeierstrassSemigroup hF (P ∘ e) := by
  have hdiv : multipointWeierstrassDivisor P (tupleExtend e v) =
      multipointWeierstrassDivisor (P ∘ e) v := by
    rw [multipointWeierstrassDivisor_def, multipointWeierstrassDivisor_def,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e.toEmbedding))]
    · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun r _ ↦ by simp
    · intro j _ hjnot
      have hj : ∀ r : Fin t, j ≠ e r := fun r hr ↦
        hjnot (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, hr.symm⟩)
      rw [tupleExtend_apply_of_forall_ne e v hj, Nat.cast_zero, zero_smul]
  simp [hdiv]

/-- Matthews' **multipoint minimal generating set** `\tilde{Γ}(P₁, …, P_s)`. -/
def multipointMinimalGeneratingSet (hF : IsFunctionField k F) {s : ℕ}
    (P : Fin s → Place k F) : Set (Fin s → ℕ) :=
  {u | ∃ t : ℕ, 1 ≤ t ∧ ∃ (e : Fin t ↪o Fin s) (v : Fin t → ℕ),
    v ∈ multipointGamma hF (P ∘ e) ∧ tupleExtend e v = u}

theorem multipointMinimalGeneratingSet_def (hF : IsFunctionField k F) {s : ℕ}
    (P : Fin s → Place k F) : multipointMinimalGeneratingSet hF P =
      {u | ∃ t : ℕ, 1 ≤ t ∧ ∃ (e : Fin t ↪o Fin s) (v : Fin t → ℕ),
        v ∈ multipointGamma hF (P ∘ e) ∧ tupleExtend e v = u} := by
  rw [multipointMinimalGeneratingSet]

@[simp, grind =] theorem mem_multipointMinimalGeneratingSet_iff {hF : IsFunctionField k F} {s : ℕ}
    {P : Fin s → Place k F} {u : Fin s → ℕ} : u ∈ multipointMinimalGeneratingSet hF P ↔
      ∃ t : ℕ, 1 ≤ t ∧ ∃ (e : Fin t ↪o Fin s) (v : Fin t → ℕ),
        v ∈ multipointGamma hF (P ∘ e) ∧ tupleExtend e v = u := by
  rw [multipointMinimalGeneratingSet]; rfl

/-- `multipointMinimalGeneratingSet hF P ⊆ multipointWeierstrassSemigroup hF P`. -/
theorem multipointMinimalGeneratingSet_subset (hF : IsFunctionField k F) {s : ℕ}
    (P : Fin s → Place k F) :
    multipointMinimalGeneratingSet hF P ⊆ multipointWeierstrassSemigroup hF P := by
  rintro _ ⟨t, -, e, v, hv, rfl⟩
  exact (tupleExtend_mem_multipointWeierstrassSemigroup_iff hF P e v).mpr
    (multipointGamma_subset hF (P ∘ e) hv)

/-- For `1 ≤ s`, `0 ∈ multipointMinimalGeneratingSet hF P`. -/
theorem zero_mem_multipointMinimalGeneratingSet (hF : IsFunctionField k F) {s : ℕ} (hs : 1 ≤ s)
    (P : Fin s → Place k F) : 0 ∈ multipointMinimalGeneratingSet hF P := by
  let e : Fin 1 ↪o Fin s := OrderEmbedding.ofStrictMono (fun _ ↦ ⟨0, hs⟩) fun i j hij ↦
    absurd (Subsingleton.elim i j) hij.ne
  refine ⟨1, le_rfl, e, 0, ?_, ?_⟩
  · rw [multipointGamma_of_le_one hF le_rfl]; exact zero_mem_multipointWeierstrassSemigroup hF _
  · ext j; by_cases hj : j = e 0
    · subst hj; simp
    · exact tupleExtend_apply_of_forall_ne e 0 fun r ↦ by rwa [Subsingleton.elim r 0]

/-- Unconditionally on `|k|`, for `1 ≤ s`, every `a ∈ multipointWeierstrassSemigroup hF P` and
every coordinate `i : Fin s` admit `u ∈ multipointMinimalGeneratingSet hF P` with `u ≤ a` and
`u i = a i`. -/
theorem exists_mem_multipointMinimalGeneratingSet_le (hF : IsFunctionField k F)
    {s : ℕ} (hs : 1 ≤ s) {P : Fin s → Place k F} {a : Fin s → ℕ}
    (ha : a ∈ multipointWeierstrassSemigroup hF P) (i : Fin s) :
    ∃ u ∈ multipointMinimalGeneratingSet hF P, u ≤ a ∧ u i = a i := by
  classical
  rcases eq_or_ne (a i) 0 with hai0 | hai0
  · exact ⟨0, zero_mem_multipointMinimalGeneratingSet hF hs P, fun _ ↦ Nat.zero_le _, hai0.symm⟩
  · have hex_sum : ∃ m : ℕ, ∃ b ∈ multipointWeierstrassSemigroup hF P,
        b ≤ a ∧ b i = a i ∧ ∑ r : Fin s, b r = m := ⟨∑ r, a r, a, ha, le_rfl, rfl, rfl⟩
    obtain ⟨u, huH, hua, hui, husum⟩ := Nat.find_spec hex_sum
    have hmin_u : IsMinimalInFiber (multipointWeierstrassSemigroup hF P) i u := by
      refine ⟨huH, fun b hb hbi hbu ↦ ?_⟩
      have hm_le := Nat.find_min' hex_sum ⟨b, hb, hbu.trans hua, hbi.trans hui, rfl⟩
      have hsum_eq := le_antisymm (Finset.sum_le_sum fun r _ ↦ hbu r) (husum ▸ hm_le)
      ext r; exact (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ hbu q)).mp hsum_eq r (Finset.mem_univ r)
    let T : Finset (Fin s) := Finset.univ.filter fun r : Fin s ↦ 0 < u r
    have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
    let t : ℕ := T.card; have ht_pos : 1 ≤ t := Finset.card_pos.mpr ⟨i, hiT⟩
    let e : Fin t ↪o Fin s := T.orderEmbOfFin rfl
    have hmem_T : ∀ j : Fin s, (∃ r : Fin t, e r = j) ↔ j ∈ T := fun j ↦ by
      rw [← Set.mem_range, Finset.range_orderEmbOfFin T rfl, Finset.mem_coe]
    let v : Fin t → ℕ := tupleRestrict e u
    have hext_v : tupleExtend e v = u := by
      ext j; by_cases hjT : j ∈ T
      · obtain ⟨r, rfl⟩ := (hmem_T j).mpr hjT; simp [v]
      · have hj_ne : ∀ r : Fin t, j ≠ e r := fun r hr ↦ hjT ((hmem_T j).mp ⟨r, hr.symm⟩)
        have huj0 : u j = 0 := Nat.eq_zero_of_not_pos fun hp ↦
          hjT (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
        rw [tupleExtend_apply_of_forall_ne e v hj_ne, huj0]
    have hvH : v ∈ multipointWeierstrassSemigroup hF (P ∘ e) :=
      (tupleExtend_mem_multipointWeierstrassSemigroup_iff hF P e v).mp (hext_v.symm ▸ huH)
    have hv_gamma : v ∈ multipointGamma hF (P ∘ e) := by
      by_cases ht1 : t ≤ 1
      · rwa [multipointGamma_of_le_one hF ht1]
      · rw [mem_multipointGamma_iff_of_two_le hF (by omega)]
        have hv_pos : ∀ r : Fin t, 0 < v r := fun r ↦
          (Finset.mem_filter.mp ((hmem_T (e r)).mp ⟨r, rfl⟩)).2
        obtain ⟨r₀, hr₀⟩ := (hmem_T i).mpr hiT
        refine ⟨hv_pos, r₀, hvH, fun w hw hwr₀ hle_wv ↦ ?_⟩
        have hw'_mem := (tupleExtend_mem_multipointWeierstrassSemigroup_iff hF P e w).mpr hw
        have hw'_i : tupleExtend e w i = u i := by
          rw [← hr₀, tupleExtend_apply_embedding, hwr₀]; rfl
        have hw'_le : tupleExtend e w ≤ u := fun j ↦ by
          by_cases hj_r : ∃ r : Fin t, e r = j
          · obtain ⟨r, rfl⟩ := hj_r; simpa [v] using hle_wv r
          · push Not at hj_r
            rw [tupleExtend_apply_of_forall_ne e w fun r ↦ (hj_r r).symm]; exact Nat.zero_le _
        simpa [v] using congrArg (tupleRestrict e)
          (hmin_u.2 (tupleExtend e w) hw'_mem hw'_i hw'_le)
    exact ⟨u, ⟨t, ht_pos, e, v, hv_gamma, hext_v⟩, hua, hui⟩

/-- **Matthews' supremum generation theorem**: for `2 ≤ s`, injective places `P`, and
`(s : ℕ∞) ≤ ENat.card k`, `multipointWeierstrassSemigroup hF P` equals the set of coordinatewise
suprema `Finset.univ.sup' hne u` of `s`-tuples `u` in `multipointMinimalGeneratingSet hF P`. -/
theorem multipointWeierstrassSemigroup_eq_sup_minimalGeneratingSet (hF : IsFunctionField k F)
    {s : ℕ} (hs : 2 ≤ s) (hcard : (s : ℕ∞) ≤ ENat.card k) {P : Fin s → Place k F}
    (hPinj : Function.Injective P) :
    multipointWeierstrassSemigroup hF P = {a | ∃ u : Fin s → Fin s → ℕ,
      (∀ i, u i ∈ multipointMinimalGeneratingSet hF P) ∧
        a = Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ u} := by
  classical
  set hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  ext a; refine ⟨fun ha ↦ ?_, ?_⟩
  · choose u hu_mem hu_le hu_diag using
      exists_mem_multipointMinimalGeneratingSet_le hF (by omega) ha
    refine ⟨u, hu_mem, le_antisymm (fun i ↦ ?_) (Finset.sup'_le hne u fun i _ ↦ hu_le i)⟩
    rw [← hu_diag i]; exact (Finset.le_sup' u (Finset.mem_univ i)) i
  · rintro ⟨u, hu, rfl⟩
    exact sup'_mem_multipointWeierstrassSemigroup hF hcard hPinj hne
      fun i _ ↦ multipointMinimalGeneratingSet_subset hF P (hu i)
end MatthewsAndHomma

section Witnesses
/-- Positive witness for `TauCeti.Place.IsSymmetricWeierstrass` on `𝔽₂(X)`: `P_∞` has genus `0`
and Frobenius number `-1 = 2 * 0 - 1`. -/
theorem isSymmetricWeierstrass_infty_ratFunc_zmod_two :
    (Place.infty (ZMod 2)).IsSymmetricWeierstrass := by
  have hF := IsFunctionField.ratFunc (ZMod 2)
  have htop : (Place.infty (ZMod 2)).weierstrassSemigroup = ⊤ :=
    (AddSubmonoid.numericalGenus_eq_zero_iff
      ((Place.infty (ZMod 2)).isNumericalSemigroup_weierstrassSemigroup hF inferInstance)).mp <| by
      rw [(Place.infty (ZMod 2)).numericalGenus_weierstrassSemigroup hF (Place.degree_infty _),
        genus_ratFunc]
  rw [Place.isSymmetricWeierstrass_iff, Place.weierstrassFrobenius_def, htop,
    AddSubmonoid.numericalFrobenius_top, genus_ratFunc]; rfl

/-- Positive witness for `multipointWeierstrassSemigroup` on `𝔽₂(X)`: `(1, 1)` belongs to the
two-point Weierstrass semigroup at `(X = 0)` and `P_∞`. -/
theorem mem_multipointWeierstrassSemigroup_one_one_ratFunc_zmod_two :
    ![1, 1] ∈ multipointWeierstrassSemigroup (IsFunctionField.ratFunc (ZMod 2))
      ![Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (0 : ZMod 2)),
        Place.infty (ZMod 2)] := by
  have hPinj := fin_two_injective_of_ne (Place.adicOfIrreducible_ne_infty
    (Polynomial.irreducible_X_sub_C (0 : ZMod 2)))
  have hPdeg : ∀ i : Fin 2, (![Place.adicOfIrreducible
      (Polynomial.irreducible_X_sub_C (0 : ZMod 2)), Place.infty (ZMod 2)] i).degree = 1 :=
    fun i ↦ by fin_cases i <;> [exact Place.degree_adicOfIrreducible_X_sub_C 0;
      exact Place.degree_infty (ZMod 2)]
  rw [mem_multipointWeierstrassSemigroup_iff_dim (IsFunctionField.ratFunc (ZMod 2))
    (two_le_enat_card (ZMod 2)) hPinj hPdeg]; intro j
  rw [Divisor.dim_ratFunc, Divisor.dim_ratFunc, Divisor.degree_sub,
    degree_multipointWeierstrassDivisor hPdeg, Divisor.degree_ofPoint, hPdeg j, Fin.sum_univ_two]
  simp

/-- Negative witness for `multipointGamma` on `𝔽₂(X)`: `(1, 1)` does *not* belong to
`multipointGamma` at `(X = 0)` and `P_∞` because `𝔽₂(X)` has genus `0` and no Weierstrass gaps. -/
theorem notMem_multipointGamma_one_one_ratFunc_zmod_two :
    ![1, 1] ∉ multipointGamma (IsFunctionField.ratFunc (ZMod 2))
      ![Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (0 : ZMod 2)),
        Place.infty (ZMod 2)] := fun hmem ↦ by
  have hPinj := fin_two_injective_of_ne (Place.adicOfIrreducible_ne_infty
    (Polynomial.irreducible_X_sub_C (0 : ZMod 2)))
  have hPdeg : ∀ i : Fin 2, (![Place.adicOfIrreducible
      (Polynomial.irreducible_X_sub_C (0 : ZMod 2)), Place.infty (ZMod 2)] i).degree = 1 :=
    fun i ↦ by fin_cases i <;> [exact Place.degree_adicOfIrreducible_X_sub_C 0;
      exact Place.degree_infty (ZMod 2)]
  exact (Place.infty (ZMod 2)).not_isGap_of_two_mul_genus_le (IsFunctionField.ratFunc (ZMod 2))
    inferInstance (n := 1) (by rw [genus_ratFunc]; omega)
    (isGap_of_mem_multipointGamma (IsFunctionField.ratFunc (ZMod 2)) (by decide) hPinj hPdeg hmem 1)
end Witnesses
end FunctionField.Weierstrass

namespace TauCeti.Divisor
section RestrictSubfield
universe u u' v v'
variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'} [Field k] [Field k'] [Field F]
  [Field F'] [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
  [IsScalarTower k k' F'] [IsScalarTower k F F'] [FiniteDimensional F F']
private noncomputable def restrictSubfieldCoeff (D : Divisor k' F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (P : Place k F) : ℤ :=
  ((Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset.image
    fun Q ↦ ⌊(D.coeff Q : ℚ) / (Place.ramificationIdx F Q : ℚ)⌋).min'
      ((P.nonempty_toFinset_restrict_eq hF hF').image _)

private theorem finite_support_restrictSubfieldCoeff (D : Divisor k' F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') :
    (Function.support (restrictSubfieldCoeff D hF hF')).Finite := by
  refine (D.support.finite_toSet.image fun Q : Place k' F' ↦ Q.restrict k F).subset fun P hP ↦ ?_
  rw [Function.mem_support] at hP; by_contra hnot; apply hP
  have hall0 : ∀ Q ∈ (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset,
      ⌊(D.coeff Q : ℚ) / (Place.ramificationIdx F Q : ℚ)⌋ = 0 := fun Q hQ ↦ by
    have hQnot : Q ∉ D.support := fun hmem ↦ hnot ⟨Q, hmem, (Set.Finite.mem_toFinset _).mp hQ⟩
    simp [WeilDivisor.mem_support_iff.not_left.mp hQnot]
  obtain ⟨Q₀, hQ₀⟩ := P.nonempty_toFinset_restrict_eq hF hF'
  refine le_antisymm (Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨Q₀, hQ₀, hall0 Q₀ hQ₀⟩))
    (Finset.le_min' _ _ _ fun m hm ↦ ?_)
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hm; rw [hall0 Q hQ]

/-- **Maharaj's subfield divisor restriction** `Res_{F'/F}(D) : Divisor k F` along a finite
extension of function fields, with coefficient `min_{Q | P} ⌊D(Q) / e(Q | P)⌋` at `P : Place k F`.
-/
noncomputable def restrictSubfield (D : Divisor k' F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') : Divisor k F :=
  Finsupp.ofSupportFinite (restrictSubfieldCoeff D hF hF')
    (finite_support_restrictSubfieldCoeff D hF hF')

/-- Defining coefficient formula for `TauCeti.Divisor.restrictSubfield`. -/
theorem coeff_restrictSubfield (D : Divisor k' F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (P : Place k F) :
    (D.restrictSubfield hF hF').coeff P =
      ((Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset.image
        fun Q ↦ ⌊(D.coeff Q : ℚ) / (Place.ramificationIdx F Q : ℚ)⌋).min'
          ((P.nonempty_toFinset_restrict_eq hF hF').image _) := by
  rw [restrictSubfield, WeilDivisor.coeff, Finsupp.ofSupportFinite_coe, restrictSubfieldCoeff]

theorem restrictSubfield_def (D : Divisor k' F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (P : Place k F) :
    (D.restrictSubfield hF hF').coeff P =
      ((Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset.image
        fun Q ↦ ⌊(D.coeff Q : ℚ) / (Place.ramificationIdx F Q : ℚ)⌋).min'
          ((P.nonempty_toFinset_restrict_eq hF hF').image _) :=
  D.coeff_restrictSubfield hF hF' P

/-- Lower-bound universal property of `Divisor.restrictSubfield`. -/
@[simp, grind =] theorem le_coeff_restrictSubfield_iff (D : Divisor k' F')
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (P : Place k F) (m : ℤ) :
    m ≤ (D.restrictSubfield hF hF').coeff P ↔ ∀ Q : Place k' F', Q.restrict k F = P →
      m ≤ ⌊(D.coeff Q : ℚ) / (Place.ramificationIdx F Q : ℚ)⌋ := by
  rw [coeff_restrictSubfield, Finset.le_min'_iff]
  refine ⟨fun hm Q hQP ↦ hm _ (Finset.mem_image.mpr ⟨Q, (Set.Finite.mem_toFinset _).mpr hQP, rfl⟩),
    fun hm n hn ↦ ?_⟩
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hn; exact hm Q ((Set.Finite.mem_toFinset _).mp hQ)

/-- Restricting the zero divisor returns `0`. -/
@[simp] theorem restrictSubfield_zero (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') :
    (0 : Divisor k' F').restrictSubfield hF hF' = 0 := by
  refine WeilDivisor.ext fun P ↦ le_antisymm ?_ ?_
  · obtain ⟨Q, hQ⟩ := Place.restrict_surjective_of_finiteDimensional (k := k) (F := F) hF hF' P
    rw [coeff_restrictSubfield, WeilDivisor.coeff_zero]
    exact Finset.min'_le _ 0 (Finset.mem_image.mpr ⟨Q, (Set.Finite.mem_toFinset _).mpr hQ, by simp⟩)
  · rw [WeilDivisor.coeff_zero, le_coeff_restrictSubfield_iff]; intro Q _; simp

/-- `Divisor.restrictSubfield` is monotone with respect to the coefficientwise divisor order. -/
theorem restrictSubfield_mono {D₁ D₂ : Divisor k' F'} (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (hD : D₁ ≤ D₂) :
    D₁.restrictSubfield hF hF' ≤ D₂.restrictSubfield hF hF' :=
  WeilDivisor.le_iff.mpr fun P ↦ (D₂.le_coeff_restrictSubfield_iff hF hF' P _).mpr fun Q hQP ↦
    ((D₁.le_coeff_restrictSubfield_iff hF hF' P _).mp le_rfl Q hQP).trans <| Int.floor_mono <|
      div_le_div_of_nonneg_right (Int.cast_le.mpr (WeilDivisor.coeff_le_coeff hD Q))
        (Nat.cast_nonneg _)

/-- When `Q` is the unique place of `F' / k'` above `P` with ramification index `e`,
`(D.restrictSubfield hF hF').coeff P = ⌊D(Q) / e⌋`. -/
theorem coeff_restrictSubfield_of_unique_restrict (D : Divisor k' F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') {Q : Place k' F'} {P : Place k F}
    (hQP : Q.restrict k F = P) (huniq : ∀ R : Place k' F', R.restrict k F = P → R = Q) {e : ℕ}
    (he : Place.ramificationIdx F Q = e) :
    (D.restrictSubfield hF hF').coeff P = ⌊(D.coeff Q : ℚ) / (e : ℚ)⌋ := by
  refine le_antisymm ?_ ((D.le_coeff_restrictSubfield_iff hF hF' P _).mpr fun R hRP ↦ by
    rw [huniq R hRP, he])
  rw [coeff_restrictSubfield, ← he]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨Q, (Set.Finite.mem_toFinset _).mpr hQP, rfl⟩)

/-- When `Q` is totally ramified over `F` above `P` with ramification index `e`,
`(D.restrictSubfield hF hF').coeff P = ⌊D(Q) / e⌋`. -/
theorem coeff_restrictSubfield_of_isTotallyRamified (D : Divisor k' F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') {Q : Place k' F'} (hQ : Place.IsTotallyRamified F Q)
    {P : Place k F} (hQP : Q.restrict k F = P) {e : ℕ} (he : Place.ramificationIdx F Q = e) :
    (D.restrictSubfield hF hF').coeff P = ⌊(D.coeff Q : ℚ) / (e : ℚ)⌋ :=
  D.coeff_restrictSubfield_of_unique_restrict hF hF' hQP
    (fun _ hRP ↦ Place.eq_of_isTotallyRamified k F hQ (hRP.trans hQP.symm)) he

omit [Field k] [Algebra k k'] [Algebra k F] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
private lemma neg_ord_le_floor_div_iff (Q : Place k' F') {d m : ℤ} :
    -d ≤ (Place.ramificationIdx F Q : ℤ) * m ↔
      -m ≤ ⌊(d : ℚ) / (Place.ramificationIdx F Q : ℚ)⌋ := by
  have he_pos : (0 : ℚ) < (Place.ramificationIdx F Q : ℚ) :=
    Nat.cast_pos.mpr (Place.ramificationIdx_pos F Q)
  rw [Int.le_floor, le_div_iff₀ he_pos]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hq : (-d : ℚ) ≤ (Place.ramificationIdx F Q : ℚ) * (m : ℚ) := mod_cast h
    push_cast; linarith
  · have hq : -(m : ℚ) * (Place.ramificationIdx F Q : ℚ) ≤ (d : ℚ) := by simpa using h
    exact Int.cast_le.mp (show ((-d : ℤ) : ℚ) ≤ (((Place.ramificationIdx F Q : ℤ) * m : ℤ) : ℚ) by
      push_cast; linarith)

/-- **Maharaj's Riemann–Roch restriction identity**: for any `z : F`, `algebraMap F F' z ∈ L(D)`
iff `z ∈ L(D.restrictSubfield hF hF')`. -/
theorem algebraMap_mem_riemannRochSpace_iff (D : Divisor k' F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') (z : F) :
    algebraMap F F' z ∈ riemannRochSpace D ↔ z ∈ riemannRochSpace (D.restrictSubfield hF hF') := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hz0' : algebraMap F F' z ≠ 0 := (map_ne_zero (algebraMap F F')).mpr hz0
  rw [mem_riemannRochSpace_iff_neg_le_ord hz0', mem_riemannRochSpace_iff_neg_le_ord hz0]
  refine ⟨fun h P ↦ ?_, fun h Q ↦ ?_⟩
  · rw [neg_le, le_coeff_restrictSubfield_iff]; intro Q hQP
    have hQ := h Q; rw [Place.ord_algebraMap_restrict k F Q z, hQP] at hQ
    exact (neg_ord_le_floor_div_iff (F := F) Q).mp hQ
  · rw [Place.ord_algebraMap_restrict k F Q z, neg_ord_le_floor_div_iff (F := F) Q]
    exact (D.le_coeff_restrictSubfield_iff hF hF' (Q.restrict k F) _).mp
      (neg_le.mp (h (Q.restrict k F))) Q rfl

/-- Submodule preimage form of Maharaj's Riemann–Roch restriction identity across `k ⊆ k'`. -/
theorem comap_restrictScalars_riemannRochSpace_eq (D : Divisor k' F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k' F') :
    Submodule.comap (IsScalarTower.toAlgHom k F F').toLinearMap
        ((riemannRochSpace D).restrictScalars k) =
      riemannRochSpace (D.restrictSubfield hF hF') := by
  ext z; exact D.algebraMap_mem_riemannRochSpace_iff hF hF' z
end RestrictSubfield

section RestrictSameBase
universe u v v'
variable {k : Type u} {F : Type v} {F' : Type v'} [Field k] [Field F] [Field F']
  [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F']
/-- Submodule preimage form of Maharaj's Riemann–Roch restriction identity over a shared constant
field `k`. -/
theorem comap_riemannRochSpace_eq (D : Divisor k F') (hF : IsFunctionField k F)
    (hF' : IsFunctionField k F') :
    (riemannRochSpace D).comap (IsScalarTower.toAlgHom k F F').toLinearMap =
      riemannRochSpace (D.restrictSubfield hF hF') := by
  ext z; exact D.algebraMap_mem_riemannRochSpace_iff hF hF' z
end RestrictSameBase
end TauCeti.Divisor
