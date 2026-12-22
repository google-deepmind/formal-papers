module

public import PaperLib.FieldTheory.QuadraticForm.PythagorasLevel
public import PaperLib.FieldTheory.QuadraticForm.WittPrime.Harrison

import PaperLib.FieldTheory.QuadraticForm.Springer.OddDegree
import PaperLib.FieldTheory.QuadraticForm.Springer.QuadraticExact
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.LowRank

/-!
# Pfister's Local–Global Principle, Diller–Dress Theorem, and Odd-Degree Level Conservation

Building on the ordering signatures and Harrison prime ideal classification in
`PaperLib.FieldTheory.QuadraticForm.WittPrime.Harrison`, this module proves Pfister's
local–global principle characterizing additive torsion in `WittRing K` as purely $2$-primary and
equal to `RingHom.ker (totalSignature K)`, exact formulas for `nilradical (WittRing K)` and the
unit group `(WittRing K)ˣ`, the Diller–Dress theorem characterizing formally real Pythagorean
fields by torsion-freeness of `WittRing K`, odd-degree conservation of `Ring.stufe` and
`IsFormallyReal` in arbitrary characteristic, and concrete separating witnesses on `ℚ` and `ℝ`.

## Main declarations

* `TauCeti.WittRing.exists_two_pow_nsmul_eq_zero_of_mem_ker_totalSignature`,
  `TauCeti.WittRing.tfae_mem_ker_totalSignature`,
  `TauCeti.WittRing.mem_ker_totalSignature_iff_exists_nsmul_eq_zero`,
  `TauCeti.WittRing.mem_ker_totalSignature_iff_exists_two_pow_nsmul_eq_zero`,
  `TauCeti.WittRing.exists_nsmul_eq_zero_iff_exists_two_pow_nsmul_eq_zero`: Pfister's local–global
  principle characterizing `RingHom.ker (totalSignature K)` as $2$-primary torsion.
* `TauCeti.WittRing.ker_totalSignature_le_fundamentalIdeal`,
  `TauCeti.WittRing.nilradical_eq_ker_totalSignature`,
  `TauCeti.WittRing.nilradical_eq_fundamentalIdeal_of_not_isFormallyReal`,
  `TauCeti.WittRing.isUnit_iff_dimMod2_eq_one_and_orderingSignature`: nilradical and unit-group
  classifications of `WittRing K`.
* `Field.isPythagorean_iff_injective_totalSignature`,
  `Field.isPythagorean_iff_torsion_free_wittRing`, `Field.stufe_eq_of_odd_finrank`,
  `Field.isFormallyReal_iff_of_odd_finrank`: the Diller–Dress theorem and odd-degree level
  conservation.
* `TauCeti.WittRing.exists_ne_zero_mem_ker_totalSignature_rat`,
  `TauCeti.WittRing.not_injective_totalSignature_rat`,
  `TauCeti.WittRing.injective_totalSignature_real`: concrete separating witnesses on `ℚ` and `ℝ`.

## References

* Przemysław Koprowski, *Solving sums of squares in global fields*, arXiv:2111.08558 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix TensorProduct
open TauCeti PaperLib

/-! ### 1. Pfister's local–global principle, nilradical, and units of `W(K)` -/

namespace TauCeti.WittRing

section PfisterLocalGlobal

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

private theorem equivalent_weightedSumSquares_iff_matrix {F : Type*} [Field F] [Invertible (2 : F)]
    {n : ℕ} (u v : Fin n → F) :
    (QuadraticMap.weightedSumSquares F u).Equivalent (QuadraticMap.weightedSumSquares F v) ↔
      ∃ M : Matrix (Fin n) (Fin n) F, M.det ≠ 0 ∧
        Mᵀ * Matrix.diagonal v * M = Matrix.diagonal u := by
  constructor
  · rintro ⟨e⟩
    let M : Matrix (Fin n) (Fin n) F := e.toLinearEquiv.toLinearMap.toMatrix'
    have hcomp : (QuadraticMap.weightedSumSquares F v).comp e.toLinearEquiv.toLinearMap =
        QuadraticMap.weightedSumSquares F u := QuadraticMap.ext fun x ↦ e.map_app x
    refine ⟨M, ?_, ?_⟩
    · rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det]; exact Units.ne_zero _
    · simpa only [M, QuadraticForm.toMatrix'_comp, QuadraticForm.toMatrix'_weightedSumSquares,
        smul_eq_mul, mul_one] using congrArg QuadraticForm.toMatrix' hcomp
  · rintro ⟨M, hdet, hmat⟩
    have heq := Matrix.isometryEquivCongr (Matrix.det_transpose M ▸ Ne.isUnit hdet)
      (Matrix.diagonal v)
    rw [Matrix.transpose_transpose, hmat, Matrix.toQuadraticForm'_diagonal,
      Matrix.toQuadraticForm'_diagonal] at heq
    exact ⟨heq⟩

private instance invertibleTwoIntermediateField {L : Type*} [Field L] [Algebra K L]
    (E : IntermediateField K L) : Invertible (2 : E) := invertibleTwoOfBaseField K E

private theorem baseChange_eq_zero_sSup_chain {L : Type*} [Field L] [Algebra K L]
    {c : Set (IntermediateField K L)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {z : WittRing K}
    (hz : WittRing.baseChange (L := (sSup c : IntermediateField K L)) z = 0) :
    ∃ E ∈ c, WittRing.baseChange (L := E) z = 0 := by
  let F : IntermediateField K L := sSup c
  change WittRing.baseChange (L := F) z = 0 at hz
  obtain ⟨q, rfl⟩ := wittClass_surjective z; obtain ⟨p, rfl⟩ := Quotient.exists_rep q
  rw [WittRing.baseChange_wittClass, wittClass_eq_zero_iff] at hz
  have hdecomp := RegularFormClass.wittDecomposition
    (RegularFormClass.baseChange F (Quotient.mk (regularFormSetoid K) p))
  rw [hz, add_zero] at hdecomp
  set m := RegularFormClass.wittIndex
    (RegularFormClass.baseChange F (Quotient.mk (regularFormSetoid K) p))
  obtain ⟨r, hr⟩ := Quotient.exists_rep (m • hyperbolicClass K)
  have hprF : (presentedForm (RegularFormPresentation.baseChange F p)).Equivalent
      (presentedForm (RegularFormPresentation.baseChange F r)) := by
    rw [← RegularFormClass.mk_eq_mk_iff, ← RegularFormClass.baseChange_mk,
      ← RegularFormClass.baseChange_mk, hr, RegularFormClass.baseChange_nsmul,
      RegularFormClass.baseChange_hyperbolicClass, hdecomp]
  have hrk : p.1 = r.1 := by simpa using fst_eq_of_presentedForm_equivalent hprF
  rcases p with ⟨n, w⟩; rcases r with ⟨nr, wr⟩
  dsimp at hrk; subst hrk
  rw [RegularFormPresentation.baseChange_def, RegularFormPresentation.baseChange_def,
    presentedForm_eq_weightedSumSquares_coe, presentedForm_eq_weightedSumSquares_coe,
    equivalent_weightedSumSquares_iff_matrix] at hprF
  obtain ⟨M, hdet, hmat⟩ := hprF
  obtain ⟨E, hEc, hME⟩ : ∃ E ∈ c, ∀ ij : Fin n × Fin n, (M ij.1 ij.2 : L) ∈ E := by
    classical
    have hdir_sub : DirectedOn (· ≤ ·) (IntermediateField.toSubfield '' c) := by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      obtain ⟨D, hD, hAD, hBD⟩ := hc.directedOn A hA B hB
      exact ⟨D.toSubfield, ⟨D, hD, rfl⟩, hAD, hBD⟩
    let s : Finset L := Finset.univ.image fun ij : Fin n × Fin n ↦ (M ij.1 ij.2 : L)
    have hs : (s : Set L) ⊆ ⋃ E ∈ c, (E : Set L) := by
      rintro x hx
      obtain ⟨ij, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      have hm : (M ij.1 ij.2 : L) ∈ (sSup c).toSubfield := (M ij.1 ij.2).property
      rw [IntermediateField.sSup_toSubfield c hne,
        Subfield.mem_sSup_of_directedOn (hne.image _) hdir_sub] at hm
      rcases hm with ⟨_, ⟨E, hEc, rfl⟩, hijE⟩
      exact Set.mem_biUnion hEc hijE
    obtain ⟨E, hEc, hsE⟩ :=
      DirectedOn.exists_mem_subset_of_finset_subset_biUnion hne hc.directedOn hs
    exact ⟨E, hEc, fun ij ↦
      hsE (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩
  refine ⟨E, hEc, ?_⟩
  let ME : Matrix (Fin n) (Fin n) E := Matrix.of fun i j ↦ ⟨(M i j : L), hME (i, j)⟩
  let incl : E →+* F := (IntermediateField.inclusion (le_sSup hEc)).toRingHom
  have hmapM : RingHom.mapMatrix incl ME = M := by ext i j; rfl
  have hdetE : ME.det ≠ 0 := fun h0 ↦ hdet (by rw [← hmapM, ← RingHom.map_det, h0, map_zero])
  have hdiag (u : Fin n → Kˣ) :
      RingHom.mapMatrix incl (Matrix.diagonal fun k ↦ algebraMap K E (u k : K)) =
        Matrix.diagonal fun k ↦ (Units.map (algebraMap K F).toMonoidHom (u k) : F) := by
    ext a b; by_cases hab : a = b <;> simp [incl, hab]
  have hmatE : MEᵀ * Matrix.diagonal (fun i ↦ algebraMap K E (wr i : K)) * ME =
      Matrix.diagonal (fun i ↦ algebraMap K E (w i : K)) := by
    have hm1 : RingHom.mapMatrix incl
        (MEᵀ * Matrix.diagonal (fun k ↦ algebraMap K E (wr k : K)) * ME) =
        Mᵀ * Matrix.diagonal (fun k ↦ (Units.map (algebraMap K F).toMonoidHom (wr k) : F)) * M := by
      rw [map_mul, map_mul, hmapM, hdiag wr]; congr 2
    have hmap_eq := hm1.trans (hmat.trans (hdiag w).symm)
    exact Matrix.ext fun i j ↦ incl.injective (congrFun (congrFun hmap_eq i) j)
  have heqE : (presentedForm (RegularFormPresentation.baseChange E ⟨n, w⟩)).Equivalent
      (presentedForm (RegularFormPresentation.baseChange E ⟨n, wr⟩)) := by
    rw [RegularFormPresentation.baseChange_def, RegularFormPresentation.baseChange_def,
      presentedForm_eq_weightedSumSquares_coe, presentedForm_eq_weightedSumSquares_coe,
      equivalent_weightedSumSquares_iff_matrix]
    exact ⟨ME, hdetE, hmatE⟩
  rw [WittRing.baseChange_wittClass, RegularFormClass.baseChange_mk,
    RegularFormClass.mk_eq_mk_iff.mpr heqE, ← RegularFormClass.baseChange_mk, hr,
    RegularFormClass.baseChange_nsmul, RegularFormClass.baseChange_hyperbolicClass, map_nsmul,
    wittClass_hyperbolicClass, smul_zero]

/-- **Pfister's Local–Global Principle** (key implication): every element of
`RingHom.ker (totalSignature K)` is $2$-primary torsion in `WittRing K`. -/
theorem exists_two_pow_nsmul_eq_zero_of_mem_ker_totalSignature {x : WittRing K}
    (hx : x ∈ RingHom.ker (totalSignature K)) : ∃ k : ℕ, (2 ^ k : ℕ) • x = 0 := by
  by_contra hnot; push Not at hnot
  let L := AlgebraicClosure K
  let S : Set (IntermediateField K L) :=
    {F : IntermediateField K L | ∀ k : ℕ, (2 ^ k : ℕ) • WittRing.baseChange (L := F) x ≠ 0}
  have hbot : (⊥ : IntermediateField K L) ∈ S := fun k hk0 ↦
    hnot k (WittRing.baseChange_injective_of_odd_finrank (K := K)
      (L := (⊥ : IntermediateField K L))
      (by rw [IntermediateField.finrank_bot]; exact ⟨0, rfl⟩)
      (by simpa only [map_nsmul, map_zero] using hk0))
  obtain ⟨E, -, hE⟩ := zorn_le_nonempty₀ S
    (fun c hcS hchain F₀ hF₀ ↦ ⟨sSup c, fun k hk0 ↦ by
      rw [← map_nsmul] at hk0
      obtain ⟨E₀, hE₀c, hE₀0⟩ := baseChange_eq_zero_sSup_chain hchain ⟨F₀, hF₀⟩ hk0
      rw [map_nsmul] at hE₀0; exact hcS hE₀c k hE₀0,
      fun F hFc ↦ le_sSup hFc⟩)
    (⊥ : IntermediateField K L) hbot
  have hES : E ∈ S := hE.prop
  have hrealE : IsFormallyReal E := by
    by_contra hnot_real
    obtain ⟨m, hm⟩ := (Field.stufe_eq_top_or_exists_two_pow E).resolve_left
      (mt Field.stufe_eq_top_iff_isFormallyReal.mp hnot_real)
    exact hES (m + 1) (two_pow_succ_nsmul_eq_zero_of_stufe_eq hm _)
  have hquad (u : Eˣ) (hnu : ¬ IsSquare (u : E)) :
      ∃ (k : ℕ) (y : WittRing E),
        (2 ^ k : ℕ) • WittRing.baseChange (L := E) x = oneFoldPfisterClass u * y := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E L (u : E)) (by omega : 0 < 2)
    have hr_not : r ∉ E := fun hm ↦ hnu ⟨⟨r, hm⟩, Subtype.ext (by simpa [sq] using hr.symm)⟩
    let M : IntermediateField E L := IntermediateField.adjoin E {r}
    let E' : IntermediateField K L := M.restrictScalars K
    have hle : E ≤ E' := fun z hz ↦ IntermediateField.algebraMap_mem M ⟨z, hz⟩
    have hr_mem : r ∈ M := IntermediateField.mem_adjoin_simple_self E r
    have hnotS : E' ∉ S := fun hS ↦
      hr_not ((le_antisymm hle (hE.le_of_ge hS hle)).symm ▸ hr_mem)
    dsimp [S] at hnotS; push Not at hnotS
    obtain ⟨k, hk⟩ := hnotS
    let _ : Invertible (2 : M) := invertibleTwoOfBaseField E M
    let e : E' →+* M :=
      { toFun := fun z ↦ ⟨z.val, z.property⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let _ : Algebra E' M := e.toAlgebra
    have : IsScalarTower K E' M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hfin : Module.finrank E M = 2 :=
      E.finrank_adjoin_simple_eq_two_of_sq_mem_notMem (by rw [hr]; exact (u : E).property) hr_not
    let xr : M := ⟨r, hr_mem⟩
    have hxr_not : xr ∉ Set.range (algebraMap E M) := by
      rintro ⟨c, hc⟩; exact hr_not (show (xr : L) ∈ E from (congrArg Subtype.val hc) ▸ c.property)
    have hzM : WittRing.baseChange (L := M) ((2 ^ k : ℕ) • WittRing.baseChange (L := E) x) = 0 := by
      rw [map_nsmul, WittRing.baseChange_baseChange_apply,
        ← WittRing.baseChange_baseChange_apply (L := E') (M := M), ← map_nsmul, hk, map_zero]
    obtain ⟨y, hy⟩ := (WittRing.baseChange_eq_zero_iff_of_quadratic hfin hxr_not
      (Subtype.ext hr) _).mp hzM
    exact ⟨k, y, hy⟩
  have hsqE (a : Eˣ) : IsSquare (a : E) ∨ IsSquare (-(a : E)) := by
    by_contra hneither; push Not at hneither
    obtain ⟨k₁, y₁, hy₁⟩ := hquad a hneither.1
    obtain ⟨k₂, y₂, hy₂⟩ := hquad (-a) (by simpa using hneither.2)
    let k := max k₁ k₂
    set zE := (2 ^ k : ℕ) • WittRing.baseChange (L := E) x
    have hz₁ : zE = oneFoldPfisterClass a * ((2 ^ (k - k₁) : ℕ) • y₁) := by
      have hp : 2 ^ k = 2 ^ (k - k₁) * 2 ^ k₁ := by rw [← pow_add]; congr 1; omega
      rw [show zE = (2 ^ k : ℕ) • _ from rfl, hp, mul_nsmul', hy₁, mul_smul_comm]
    have hz₂ : zE = oneFoldPfisterClass (-a) * ((2 ^ (k - k₂) : ℕ) • y₂) := by
      have hp : 2 ^ k = 2 ^ (k - k₂) * 2 ^ k₂ := by rw [← pow_add]; congr 1; omega
      rw [show zE = (2 ^ k : ℕ) • _ from rfl, hp, mul_nsmul', hy₂, mul_smul_comm]
    have hsum_pf : oneFoldPfisterClass a + oneFoldPfisterClass (-a) = (2 : WittRing E) := by
      rw [oneFoldPfisterClass_eq, oneFoldPfisterClass_eq, neg_neg, wittClass_rankOne_neg]; ring
    have hmul_pf : oneFoldPfisterClass a * oneFoldPfisterClass (-a) = 0 := by
      rw [oneFoldPfisterClass_eq, oneFoldPfisterClass_eq, neg_neg, wittClass_rankOne_neg]
      linear_combination -(wittClass_rankOne_sq a)
    have h2zE : (2 : ℕ) • zE = 0 := by
      rw [two_nsmul, ← two_mul, ← hsum_pf, add_mul]
      conv_lhs => lhs; rw [hz₂]
      conv_lhs => rhs; rw [hz₁]
      rw [← mul_assoc, hmul_pf, zero_mul, ← mul_assoc, mul_comm _ (oneFoldPfisterClass a),
        hmul_pf, zero_mul, add_zero]
    exact hES (k + 1) (by rw [pow_succ, mul_nsmul]; exact h2zE)
  obtain ⟨β⟩ := RealSpectrum.nonempty_iff_isSemireal.mpr
    (Field.isFormallyReal_iff_isSemireal.mp hrealE)
  have hrankOne_int (a : Eˣ) :
      wittClass (Quotient.mk (regularFormSetoid E) ⟨1, fun _ ↦ a⟩) =
        (orderingSignature β (wittClass (Quotient.mk (regularFormSetoid E) ⟨1, fun _ ↦ a⟩)) :
          WittRing E) := by
    rcases hsqE a with ha | hna
    · rw [RegularFormClass.mk_rankOne_eq_one_of_isSquare (Units.isSquare_coe_iff.mp ha),
        map_one, map_one, Int.cast_one]
    · rw [← neg_neg a, wittClass_rankOne_neg (-a),
        RegularFormClass.mk_rankOne_eq_one_of_isSquare
          (Units.isSquare_coe_iff.mp (by simpa using hna)),
        map_one, map_neg, map_one, Int.cast_neg, Int.cast_one]
  have hinj_β (y : WittRing E) : (orderingSignature β y : WittRing E) = y := by
    obtain ⟨q, rfl⟩ := wittClass_surjective y
    induction q using RegularFormClass.induction_on_rankOne with
    | zero => simp
    | add_rankOne c a ih => rw [map_add, map_add, Int.cast_add, ih, ← hrankOne_int a]
  have hsig0 : orderingSignature β (WittRing.baseChange (L := E) x) = 0 := by
    rw [orderingSignature_baseChange]
    exact congrFun (RingHom.mem_ker.mp hx) (RealSpectrum.comap (algebraMap K E) β)
  have hxE0 : WittRing.baseChange (L := E) x = 0 := by
    rw [← hinj_β (WittRing.baseChange (L := E) x), hsig0, Int.cast_zero]
  exact hES 0 (by simpa using hxE0)

/-- **Pfister's Local–Global Principle, Part (1)**: for every $x \in W(K)$, the following are
equivalent:
1. $x \in \ker(\sigma_{\mathrm{tot}})$ ($\sigma_\alpha(x) = 0$ for every $\alpha \in
   \mathrm{Sper}(K)$);
2. $x$ is an additive torsion element ($\exists n \ge 1, n \bullet x = 0$);
3. $x$ is $2$-primary torsion ($\exists k \ge 0, 2^k \bullet x = 0$). -/
theorem tfae_mem_ker_totalSignature (x : WittRing K) :
    List.TFAE [x ∈ RingHom.ker (totalSignature K),
      ∃ n : ℕ, 1 ≤ n ∧ n • x = 0,
      ∃ k : ℕ, (2 ^ k : ℕ) • x = 0] := by
  tfae_have 3 → 2 := fun ⟨k, hk⟩ ↦ ⟨2 ^ k, Nat.one_le_pow k 2 (by omega), hk⟩
  tfae_have 2 → 1 := by
    rintro ⟨n, hn1, hnx⟩
    rw [mem_ker_totalSignature_iff]; intro α
    have h0 := congrArg (orderingSignature α) hnx
    rw [map_nsmul, map_zero, nsmul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  tfae_have 1 → 3 := exists_two_pow_nsmul_eq_zero_of_mem_ker_totalSignature
  tfae_finish

/-- Equivalence between vanishing total signature and additive torsion in `WittRing K`. -/
theorem mem_ker_totalSignature_iff_exists_nsmul_eq_zero {x : WittRing K} :
    x ∈ RingHom.ker (totalSignature K) ↔ ∃ n : ℕ, 1 ≤ n ∧ n • x = 0 :=
  (tfae_mem_ker_totalSignature x).out 1 2

/-- Equivalence between vanishing total signature and $2$-primary torsion in `WittRing K`. -/
theorem mem_ker_totalSignature_iff_exists_two_pow_nsmul_eq_zero {x : WittRing K} :
    x ∈ RingHom.ker (totalSignature K) ↔ ∃ k : ℕ, (2 ^ k : ℕ) • x = 0 :=
  (tfae_mem_ker_totalSignature x).out 1 3

/-- Every additive torsion element of `WittRing K` is $2$-primary torsion. -/
theorem exists_nsmul_eq_zero_iff_exists_two_pow_nsmul_eq_zero {x : WittRing K} :
    (∃ n : ℕ, 1 ≤ n ∧ n • x = 0) ↔ ∃ k : ℕ, (2 ^ k : ℕ) • x = 0 :=
  (tfae_mem_ker_totalSignature x).out 2 3

/-- **Pfister's Local–Global Principle, Part (2a)**: over a formally real field $K$,
$\ker(\sigma_{\mathrm{tot}}) \le I(K)$. -/
theorem ker_totalSignature_le_fundamentalIdeal [IsFormallyReal K] :
    RingHom.ker (totalSignature K) ≤ fundamentalIdeal K := by
  obtain ⟨α₀⟩ := RealSpectrum.nonempty_iff_isSemireal.mpr
    (Field.isFormallyReal_iff_isSemireal.mp ‹_›)
  rw [← orderingModPrimeIdeal_two α₀]
  exact le_trans (fun _ hx ↦ mem_ker_totalSignature_iff.mp hx α₀)
    (orderingPrimeIdeal_le_orderingModPrimeIdeal α₀ 2)

/-- **Pfister's Local–Global Principle, Part (2b)**: over a formally real field $K$,
`nilradical (WittRing K) = RingHom.ker (totalSignature K)`. -/
theorem nilradical_eq_ker_totalSignature [IsFormallyReal K] :
    nilradical (WittRing K) = RingHom.ker (totalSignature K) := by
  have hsInf : nilradical (WittRing K) = sInf (minimalPrimes (WittRing K)) :=
    (Ideal.sInf_minimalPrimes (I := (⊥ : Ideal (WittRing K)))).symm
  rw [hsInf, ker_totalSignature_eq_iInf_orderingPrimeIdeal]
  refine le_antisymm (le_iInf fun α ↦ sInf_le (mem_minimalPrimes_iff.mpr ⟨α, rfl⟩))
    (le_sInf fun 𝔭 h𝔭 ↦ ?_)
  obtain ⟨α, rfl⟩ := mem_minimalPrimes_iff.mp h𝔭
  exact iInf_le _ α

/-- **Pfister's Local–Global Principle, Part (2c)**: over a non-formally-real field $K$
(`¬ IsFormallyReal K`), `nilradical (WittRing K) = fundamentalIdeal K`. -/
theorem nilradical_eq_fundamentalIdeal_of_not_isFormallyReal (hnot : ¬ IsFormallyReal K) :
    nilradical (WittRing K) = fundamentalIdeal K := by
  have hempty : IsEmpty (RealSpectrum K) := by
    by_contra hne
    exact hnot (Field.isFormallyReal_iff_isSemireal.mpr
      (RealSpectrum.nonempty_iff_isSemireal.mp (not_isEmpty_iff.mp hne)))
  rw [nilradical_eq_sInf]
  refine le_antisymm (sInf_le (isMaximal_fundamentalIdeal (K := K)).isPrime) (le_sInf fun 𝔭 h𝔭 ↦ ?_)
  have : 𝔭.IsPrime := h𝔭
  by_cases h2 : (2 : WittRing K) ∈ 𝔭
  · exact ((two_mem_prime_iff 𝔭).mp h2).ge
  · exact hempty.elim (orderingOfPrimeIdeal 𝔭 h2)

/-- **Pfister's Local–Global Principle, Part (3) (Units of $W(K)$)**: an element $u \in W(K)$ is
invertible in `WittRing K` if and only if $\dim \bmod 2(u) = 1$ and $\sigma_\alpha(u) = \pm 1$ for
every ordering $\alpha \in \mathrm{Sper}(K)$. -/
theorem isUnit_iff_dimMod2_eq_one_and_orderingSignature {u : WittRing K} :
    IsUnit u ↔
      WittRing.dimMod2 u = 1 ∧
        ∀ α : RealSpectrum K, orderingSignature α u = 1 ∨ orderingSignature α u = -1 := by
  refine ⟨fun hu ↦ ⟨?_, fun α ↦ Int.isUnit_iff.mp (hu.map (orderingSignature α))⟩,
    fun ⟨hdim, hsig⟩ ↦ ?_⟩
  · simpa using congrArg Units.val (Subsingleton.elim (hu.map WittRing.dimMod2).unit 1)
  · set n : WittRing K := u ^ 2 - 1
    have hn_nil : n ∈ nilradical (WittRing K) := by
      by_cases hreal : IsFormallyReal K
      · rw [nilradical_eq_ker_totalSignature, mem_ker_totalSignature_iff]
        intro α; dsimp [n]
        rw [map_sub, map_pow, map_one, sq_eq_one_iff.mpr (hsig α), sub_self]
      · rw [nilradical_eq_fundamentalIdeal_of_not_isFormallyReal hreal, mem_fundamentalIdeal_iff]
        dsimp [n]; rw [map_sub, map_pow, map_one, hdim, one_pow, sub_self]
    have hu2_unit : IsUnit (u ^ 2) :=
      (show u ^ 2 = 1 + n by dsimp [n]; ring) ▸ (mem_nilradical.mp hn_nil).isUnit_one_add
    exact isUnit_of_mul_isUnit_left (sq u ▸ hu2_unit)

end PfisterLocalGlobal

end TauCeti.WittRing

/-! ### 2. Diller–Dress theorem and odd-degree level conservation -/

namespace Field

section DillerDress

variable {K : Type*} [Field K] [Invertible (2 : K)] [IsFormallyReal K]

private theorem anisotropic_add_self_of_isPythagorean {F : Type*} [Field F] [IsFormallyReal F]
    [IsPythagorean F] {c : RegularFormClass F} (hc : c.Anisotropic) : (c + c).Anisotropic := by
  induction c using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨n, w⟩
    rw [RegularFormClass.anisotropic_mk] at hc
    rw [RegularFormClass.mk_add_mk, RegularFormClass.anisotropic_mk,
      (equivalent_presentedForm_append_prod ⟨n, w⟩ ⟨n, w⟩).anisotropic_iff]
    rintro ⟨x, y⟩ hxy
    choose z hz using fun i ↦ IsPythagorean.add_sq_isSquare (x i) (y i)
    have hQz : presentedForm ⟨n, w⟩ z = 0 := by
      rw [QuadraticMap.prod_apply, presentedForm_apply, presentedForm_apply,
        ← Finset.sum_add_distrib] at hxy
      rw [presentedForm_apply]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hxy
      rw [← sq (x i), ← sq (y i), ← mul_add, hz i]
    have hxy0 (i : Fin n) : x i ^ 2 + y i ^ 2 = 0 := by
      rw [hz i, congrFun (hc z hQz) i, Pi.zero_apply, mul_zero]
    exact Prod.ext
      (funext fun i ↦ sq_eq_zero_iff.mp (IsFormallyReal.eq_zero_of_add_right
        (IsSquare.sq (x i)).isSumSq (IsSquare.sq (y i)).isSumSq (hxy0 i)))
      (funext fun i ↦ sq_eq_zero_iff.mp (IsFormallyReal.eq_zero_of_add_left
        (IsSquare.sq (x i)).isSumSq (IsSquare.sq (y i)).isSumSq (hxy0 i)))

private theorem two_nsmul_eq_zero_imp_eq_zero [IsPythagorean K] {y : WittRing K}
    (hy : (2 : ℕ) • y = 0) : y = 0 := by
  obtain ⟨c, rfl⟩ := wittClass_surjective y
  rw [← wittClass_anisotropicPart c] at hy ⊢
  rw [two_nsmul, ← map_add, wittClass_eq_zero_iff, RegularFormClass.anisotropicPart_eq_self
    (anisotropic_add_self_of_isPythagorean (RegularFormClass.anisotropic_anisotropicPart c))] at hy
  have hr := congrArg RegularFormClass.rank hy
  rw [RegularFormClass.rank_add, RegularFormClass.rank_zero] at hr
  rw [RegularFormClass.rank_eq_zero_iff.mp (by omega : c.anisotropicPart.rank = 0), map_zero]

private theorem two_pow_nsmul_eq_zero_imp_eq_zero [IsPythagorean K] :
    ∀ {k : ℕ} {x : WittRing K}, (2 ^ k : ℕ) • x = 0 → x = 0
  | 0, x, hx => by simpa using hx
  | k + 1, x, hx => by
    rw [pow_succ, mul_nsmul] at hx
    exact two_pow_nsmul_eq_zero_imp_eq_zero (two_nsmul_eq_zero_imp_eq_zero hx)

/-- **Diller–Dress Theorem** (injectivity form): a formally real field $K$ ($\mathrm{char}(K) \neq
2$) is Pythagorean if and only if `TauCeti.WittRing.totalSignature K` is injective. -/
theorem isPythagorean_iff_injective_totalSignature :
    IsPythagorean K ↔ Function.Injective (WittRing.totalSignature K) := by
  refine ⟨fun hpyth ↦ ?_, fun hinj ↦ ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨k, hk⟩ := WittRing.exists_two_pow_nsmul_eq_zero_of_mem_ker_totalSignature hx
    exact two_pow_nsmul_eq_zero_imp_eq_zero hk
  · rw [isPythagorean_iff_forall_one_add_sq_isSquare]; intro a
    have h1a2_ne : (1 : K) + a ^ 2 ≠ 0 := fun h0 ↦ one_ne_zero (α := K) <|
      IsFormallyReal.eq_zero_of_add_right IsSumSq.one (IsSquare.sq a).isSumSq h0
    let u : Kˣ := Units.mk0 (1 + a ^ 2) h1a2_ne
    have hpf0 : oneFoldPfisterClass u = 0 := hinj <| by
      rw [map_zero]; ext α; classical
      rw [WittRing.totalSignature_apply, Pi.zero_apply,
        WittRing.orderingSignature_oneFoldPfisterClass]
      split_ifs with huα
      · rfl
      · exact absurd (add_mem (one_mem α) (α.sq_mem a)) huα
    have hbin_eq : Quotient.mk (regularFormSetoid K) ⟨2, ![1, -u]⟩ =
        1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -u⟩ := by
      rw [← RegularFormClass.mk_rankOne_one, RegularFormClass.mk_rankOne_add_mk_rankOne_eq_two]
    have hiso : ¬ RegularFormClass.Anisotropic
        (Quotient.mk (regularFormSetoid K) ⟨2, ![1, -u]⟩) := fun hani ↦ by
      have hw : wittClass (Quotient.mk (regularFormSetoid K) ⟨2, ![1, -u]⟩) = 0 := by
        rw [hbin_eq, map_add, map_one, ← oneFoldPfisterClass_eq, hpf0]
      rw [wittClass_eq_zero_iff, RegularFormClass.anisotropicPart_eq_self hani] at hw
      have hrk := congrArg RegularFormClass.rank hw; simp at hrk
    rw [RegularFormClass.not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two
        (RegularFormClass.rank_mk _),
      RegularFormClass.discr_mk, Fin.prod_univ_two] at hiso
    dsimp only at hiso
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul, ← neg_one_mul u,
      squareClass_mul] at hiso
    have hu0 : squareClass u = 0 := by
      have h := congrArg (fun x ↦ -squareClass (-1 : Kˣ) + x) hiso
      simpa only [neg_add_cancel_left, neg_add_cancel] using h
    rwa [squareClass_eq_zero_iff, ← Units.isSquare_coe_iff] at hu0

/-- **Diller–Dress Theorem** (torsion-free Witt ring form): a formally real field $K$
($\mathrm{char}(K) \neq 2$) is Pythagorean if and only if `WittRing K` is additively
torsion-free. -/
theorem isPythagorean_iff_torsion_free_wittRing :
    IsPythagorean K ↔ ∀ x : WittRing K, (∃ n : ℕ, 1 ≤ n ∧ n • x = 0) → x = 0 := by
  rw [isPythagorean_iff_injective_totalSignature, RingHom.injective_iff_ker_eq_bot,
    Submodule.eq_bot_iff]
  exact forall_congr' fun _ ↦ by rw [WittRing.mem_ker_totalSignature_iff_exists_nsmul_eq_zero]

end DillerDress

section OddDegreeLevel

/-- **Odd-Degree Level Conservation**: for any finite field extension $L / K$ of odd degree (in
arbitrary characteristic, including $\mathrm{char}(K) = 2$), `Ring.stufe L = Ring.stufe K`. -/
theorem stufe_eq_of_odd_finrank {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (hodd : Odd (Module.finrank K L)) :
    Ring.stufe L = Ring.stufe K := by
  refine le_antisymm (Ring.stufe_le_of_ringHom (algebraMap K L)) (le_sInf ?_)
  rintro _ ⟨m, hm1, rfl, hmem⟩
  obtain ⟨f, hf⟩ := Ring.mem_sumSqBounded_iff.mp hmem
  let Q : QuadraticForm K (Fin (m + 1) → K) :=
    QuadraticMap.weightedSumSquares K (fun _ : Fin (m + 1) ↦ (1 : K))
  have hisoL : ¬ (Q.charFreeBaseChange L).Anisotropic := by
    let v : Fin (m + 1) → L := Fin.cons 1 f
    let z : L ⊗[K] (Fin (m + 1) → K) := ∑ i : Fin (m + 1), v i ⊗ₜ[K] Pi.single i (1 : K)
    have hz0 : z ≠ 0 := fun h0 ↦ by
      let eval0 : L ⊗[K] (Fin (m + 1) → K) →ₗ[L] L :=
        (TensorProduct.AlgebraTensorModule.rid K L L).toLinearMap.comp
          ((LinearMap.proj (R := K) (φ := fun _ : Fin (m + 1) ↦ K) (0 : Fin (m + 1))).baseChange L)
      have he : eval0 z = 1 := by
        rw [map_sum, Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [eval0, v]
        · intro i _ hi0; simp [eval0, Pi.single_eq_of_ne hi0.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [h0, map_zero] at he; exact one_ne_zero he.symm
    have hQz : Q.charFreeBaseChange L z = 0 := by
      rw [QuadraticMap.map_sum]
      have hoff : (∑ ij ∈ (Finset.univ : Finset (Fin (m + 1))).sym2 with ¬ij.IsDiag,
          QuadraticMap.polarSym2 (Q.charFreeBaseChange L)
            (Sym2.map (fun i ↦ v i ⊗ₜ[K] Pi.single i (1 : K)) ij)) = 0 := by
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        rcases ij with ⟨i, j⟩
        have hij_ne : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using (Finset.mem_filter.mp hij).2
        rw [Sym2.map_mk, QuadraticMap.polarSym2_sym2Mk, QuadraticForm.polar_charFreeBaseChange_tmul]
        have hp0 : QuadraticMap.polar Q (Pi.single i (1 : K)) (Pi.single j (1 : K)) = 0 := by
          rw [QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply,
            QuadraticMap.weightedSumSquares_apply, QuadraticMap.weightedSumSquares_apply,
            ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hki : k = i
          · subst hki; simp [Pi.single_eq_of_ne hij_ne]
          · by_cases hkj : k = j
            · subst hkj; simp [Pi.single_eq_of_ne hij_ne.symm]
            · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
        rw [hp0, zero_smul]
      have hdiag : (∑ i : Fin (m + 1), Q.charFreeBaseChange L (v i ⊗ₜ[K] Pi.single i (1 : K))) =
          ∑ i : Fin (m + 1), v i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [QuadraticForm.charFreeBaseChange_tmul, show Q (Pi.single i (1 : K)) = 1 by
          rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
          · simp
          · intro _ _ hki; simp [Pi.single_eq_of_ne hki]
          · exact fun h ↦ absurd (Finset.mem_univ _) h, one_smul]
      rw [hoff, add_zero, hdiag, Fin.sum_univ_succ]
      simp only [v, Fin.cons_zero, Fin.cons_succ, one_pow, ← hf]; ring
    exact fun hani ↦ hz0 (hani z hQz)
  obtain ⟨u, hu0, hQu⟩ := (QuadraticMap.not_anisotropic_iff_exists Q).mp
    (mt (QuadraticForm.anisotropic_charFreeBaseChange_iff_of_odd_finrank hodd).mpr hisoL)
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (m + 1), u i ≠ 0 := Function.ne_iff.mp hu0
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
  have hQu' : ∑ j : Fin (m + 1), (u (σ j)) ^ 2 = 0 := by
    rw [Equiv.sum_comp σ fun j ↦ (u j) ^ 2]
    simpa [Q, QuadraticMap.weightedSumSquares_apply, ← pow_two] using hQu
  rw [Fin.sum_univ_succ, Equiv.swap_apply_left] at hQu'
  refine (Ring.stufe_le_nat_iff hm1).mpr ⟨fun j ↦ u (σ j.succ) / u i₀, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hi₀)
  have hdiv : (u i₀) ^ 2 * ∑ j : Fin m, (u (σ j.succ) / u i₀) ^ 2 =
      ∑ j : Fin m, (u (σ j.succ)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
  rw [hdiv, show ∑ j : Fin m, (u (σ j.succ)) ^ 2 = -(u i₀) ^ 2 by linear_combination hQu']; ring

/-- **Odd-Degree Conservation of Formal Reality**: for any finite field extension $L / K$ of odd
degree (in arbitrary characteristic), $L$ is formally real if and only if $K$ is formally real. -/
theorem isFormallyReal_iff_of_odd_finrank {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (hodd : Odd (Module.finrank K L)) :
    IsFormallyReal L ↔ IsFormallyReal K := by
  rw [← stufe_eq_top_iff_isFormallyReal, ← stufe_eq_top_iff_isFormallyReal,
    stufe_eq_of_odd_finrank hodd]

end OddDegreeLevel

end Field

/-! ### 3. Concrete non-vacuity and separating witnesses (`ℚ` and `ℝ`) -/

section ConcreteWitnesses

namespace TauCeti.WittRing

private lemma three_notMem_sumSqBounded_two_rat : (3 : ℚ) ∉ Ring.sumSqBounded ℚ 2 := by
  rintro ⟨f, hf⟩; rw [Fin.sum_univ_two] at hf
  let a := f 0; let b := f 1; let d : ℕ := a.den * b.den
  let x : ℤ := a.num * b.den; let y : ℤ := b.num * a.den
  have hx_eq : (x : ℚ) = a * d := by
    simp only [x, d, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← mul_assoc, Rat.mul_den_eq_num]
  have hy_eq : (y : ℚ) = b * d := by
    simp only [y, d, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    rw [mul_comm (a.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have hint : x ^ 2 + y ^ 2 = 3 * (d : ℤ) ^ 2 := by
    exact_mod_cast (show (x : ℚ) ^ 2 + (y : ℚ) ^ 2 = 3 * (d : ℚ) ^ 2 by
      rw [hx_eq, hy_eq]; linear_combination -(d : ℚ) ^ 2 * hf)
  have hnat : 3 * d ^ 2 = x.natAbs ^ 2 + y.natAbs ^ 2 := by
    exact_mod_cast (by rw [Int.natAbs_pow_two, Int.natAbs_pow_two, hint] :
      3 * (d : ℤ) ^ 2 = (x.natAbs ^ 2 + y.natAbs ^ 2 : ℤ))
  obtain ⟨u, v, huv, hsq⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp ⟨x.natAbs, y.natAbs, hnat⟩
  have hne : 3 * d ^ 2 ≠ 0 := by positivity
  have huv_ne : u ^ 2 ≠ 0 ∧ v ≠ 0 := mul_ne_zero_iff.mp (huv ▸ hne)
  have hfac := congrArg (fun n : ℕ ↦ n.factorization 3) huv
  simp only [Nat.factorization_mul (by omega : 3 ≠ 0) (by positivity : d ^ 2 ≠ 0),
    Nat.factorization_mul huv_ne.1 huv_ne.2, Nat.factorization_pow, add_apply,
    smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_three] at hfac
  have hv3 : 3 ∈ v.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hv3 hsq rfl

/-- **Active Pfister torsion witness on `ℚ`**: the two-fold Pfister class
$2 \bullet \langle\langle 3 \rangle\rangle = \langle\langle -1, 3 \rangle\rangle \in W(\mathbb{Q})$
is nonzero (since $3 \notin \Sigma_2(\mathbb{Q})$), lies in `ker (totalSignature ℚ)`, and satisfies
$2 \bullet x = 0$ (since $3 = 1^2 + 1^2 + 1^2 + 0^2 \in \Sigma_4(\mathbb{Q})$). -/
theorem exists_ne_zero_mem_ker_totalSignature_rat :
    ∃ x : WittRing ℚ, x ≠ 0 ∧ x ∈ RingHom.ker (totalSignature ℚ) ∧ (2 : ℕ) • x = 0 := by
  let u3 : ℚˣ := Units.mk0 3 (by norm_num)
  let w : WittRing ℚ := (2 : ℕ) • oneFoldPfisterClass u3
  refine ⟨w, fun hw0 ↦ ?_, ?_, ?_⟩
  · have hw_pf : w = pfisterClass ![-1, u3] := by
      dsimp [w]; rw [pfisterClass_two, oneFoldPfisterClass_neg_one, smul_mul_assoc, one_mul]
    rw [hw_pf, ← Field.mem_unitValueSet_one_neg_iff_pfisterClass_eq_zero,
      show (![(1 : ℚ), -((-1 : ℚˣ) : ℚ)] : Fin 2 → ℚ) = fun _ ↦ 1 by ext i; fin_cases i <;> simp,
      ← Ring.unit_mem_sumSqBounded_iff_mem_unitValueSet] at hw0
    exact three_notMem_sumSqBounded_two_rat hw0
  · rw [mem_ker_totalSignature_iff]; intro α
    rw [Subsingleton.elim α (RealSpectrum.ofLinearOrder ℚ), orderingSignature_ofLinearOrder]
    dsimp [w]
    rw [map_nsmul, oneFoldPfisterClass_eq, map_add, map_one, WittRing.signature_wittClass,
      RegularFormClass.signature_mk_rankOne]
    split_ifs with hlt
    · exact absurd hlt (by simp [u3])
    · norm_num
  · have hmem4 : u3 ∈ QuadraticMap.unitValueSet
        (presentedForm (⟨2 ^ 2, pfisterForm ![-1, -1]⟩)) := by
      rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff, Set.mem_range]
      refine ⟨![1, 1, 1, 0], ?_⟩
      change presentedForm ⟨4, pfisterForm ![-1, -1]⟩ ![1, 1, 1, 0] = (u3 : ℚ)
      rw [presentedForm_apply, pfisterForm_two, Fin.sum_univ_four]; simp [u3]; norm_num
    have hsim := (QuadraticForm.mk_rankOne_mul_pfisterFormClass_eq_iff ![-1, -1] u3).mpr hmem4
    have h4 : wittClass (pfisterFormClass ![-1, -1]) = (4 : ℕ) • (1 : WittRing ℚ) := by
      rw [wittClass_pfisterFormClass, pfisterClass_two, oneFoldPfisterClass_neg_one]
      simp [nsmul_eq_mul]; norm_num
    have hmul_u3 : wittClass (pfisterFormClass ![-1, -1]) *
        wittClass (Quotient.mk (regularFormSetoid ℚ) ⟨1, fun _ ↦ -u3⟩) =
        -wittClass (pfisterFormClass ![-1, -1]) := by
      rw [wittClass_rankOne_neg, mul_neg, ← map_mul, mul_comm, hsim]
    have h0 : wittClass (pfisterFormClass ![-1, -1]) * oneFoldPfisterClass u3 = 0 := by
      rw [oneFoldPfisterClass_eq, mul_add, mul_one, hmul_u3, add_neg_cancel]
    rw [h4, smul_mul_assoc, one_mul] at h0
    dsimp [w]; rwa [← mul_nsmul]

/-- Separating negative witness: `totalSignature ℚ` is *not* injective. -/
theorem not_injective_totalSignature_rat : ¬ Function.Injective (totalSignature ℚ) := fun hinj ↦ by
  obtain ⟨x, hx0, hxker, -⟩ := exists_ne_zero_mem_ker_totalSignature_rat
  exact hx0 (hinj ((RingHom.mem_ker.mp hxker).trans (map_zero _).symm))

/-- Separating positive witness: `totalSignature ℝ` *is* injective (`ℝ` is Pythagorean). -/
theorem injective_totalSignature_real : Function.Injective (totalSignature ℝ) :=
  Field.isPythagorean_iff_injective_totalSignature.mp inferInstance

end TauCeti.WittRing

end ConcreteWitnesses
