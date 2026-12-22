module

public import PaperLib.Analysis.Normed.AbsoluteValue.Nonarchimedean
public import TauCeti.Analysis.AbsoluteValue.Equivalence

/-!
# Equivalence Invariants, Ostrowski's Canonical Classification on `ℚ`, and Weak Approximation

This module develops structural invariants of equivalence of absolute values, refines Ostrowski's
theorem on `ℚ` into unique canonical standard representatives and exact real-power
parameterizations in both the nonarchimedean and archimedean regimes, and derives unconditional,
nonzero, and simultaneous small-and-large weak approximation consequences over arbitrary fields.

## Main declarations

* `PaperLib.AbsoluteValue.IsEquiv.under`, `PaperLib.AbsoluteValue.IsEquiv.of_liesOver`:
  restriction invariance of equivalence of absolute values along faithful algebra structure maps.
* `PaperLib.AbsoluteValue.IsEquiv.isNonarchimedean_iff`: equivalence invariance of
  `IsNonarchimedean` on arbitrary commutative semirings.
* `PaperLib.AbsoluteValue.IsEquiv.unitBallSubring_eq`,
  `PaperLib.AbsoluteValue.IsEquiv.image_val_openUnitBallIdeal_eq`,
  `PaperLib.AbsoluteValue.IsEquiv.openUnitBallIdeal_heq`,
  `PaperLib.AbsoluteValue.IsEquiv.toValuationSubring_eq`: invariance of closed unit-ball subrings,
  open unit-ball ideals, and valuation subrings under equivalence of nonarchimedean absolute
  values.
* `PaperLib.AbsoluteValue.rpow_eq_rpow_iff`,
  `PaperLib.AbsoluteValue.IsEquiv.existsUnique_rpow_eq`,
  `PaperLib.AbsoluteValue.IsEquiv.exponent`, `PaperLib.AbsoluteValue.IsEquiv.exponent_pos`,
  `PaperLib.AbsoluteValue.IsEquiv.rpow_exponent_apply`,
  `PaperLib.AbsoluteValue.IsEquiv.exponent_unique`: uniqueness and extraction of the positive real
  scaling exponent between equivalent nontrivial absolute values on a field.
* `PaperLib.Rat.AbsoluteValue.isStandard_iff`,
  `PaperLib.Rat.AbsoluteValue.not_isStandard_trivial`,
  `PaperLib.Rat.AbsoluteValue.padic_isEquiv_padic_iff`,
  `PaperLib.Rat.AbsoluteValue.padic_eq_padic_iff`,
  `PaperLib.Rat.AbsoluteValue.IsStandard.isNonarchimedean_iff`,
  `PaperLib.Rat.AbsoluteValue.IsStandard.not_isNonarchimedean_iff`,
  `PaperLib.Rat.AbsoluteValue.exists_isStandard_and_not_isStandard`: separation and archimedean vs.
  nonarchimedean classification of standard absolute values on `ℚ`.
* `PaperLib.Rat.AbsoluteValue.existsUnique_isStandard_isEquiv`,
  `PaperLib.Rat.AbsoluteValue.standardRepr`,
  `PaperLib.Rat.AbsoluteValue.isStandard_standardRepr`,
  `PaperLib.Rat.AbsoluteValue.isEquiv_standardRepr`,
  `PaperLib.Rat.AbsoluteValue.standardRepr_eq_of_isStandard_isEquiv`: unique canonical standard
  Ostrowski representative of any nontrivial real-valued absolute value on `ℚ`.
* `PaperLib.Rat.AbsoluteValue.existsUnique_prime_rpow_padic`,
  `PaperLib.Rat.AbsoluteValue.existsUnique_prime_nonarchRpow_padic`,
  `PaperLib.Rat.AbsoluteValue.existsUnique_rpow_real`,
  `PaperLib.Rat.AbsoluteValue.existsUnique_real_rpow_eq`: exact power parameterizations of all
  nontrivial nonarchimedean and archimedean absolute values on `ℚ`.
* `PaperLib.AbsoluteValue.isNontrivial_and_eq_and_exists_forall_apply_sub_lt_of_isStandard`,
  `PaperLib.AbsoluteValue.exists_forall_apply_sub_lt_of_isStandard`,
  `PaperLib.AbsoluteValue.exists_ne_zero_forall_apply_sub_lt`,
  `PaperLib.AbsoluteValue.exists_forall_lt_and_forall_gt`,
  `PaperLib.Rat.AbsoluteValue.exists_sub_lt_real_padic_two_padic_three`: unconditional weak
  approximation for places agreeing on `ℕ` with standard absolute values on `ℚ`, nonzero
  simultaneous approximation, simultaneous small-and-large separation, and a concrete three-place
  rational witness.

## References

* J. W. S. Cassels, *Local Fields*, Cambridge University Press, Cambridge, 1986.
* J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften, Vol. 322,
  Springer-Verlag, Berlin, 1999.
* Michel L. Lapidus, Hùng Lũ', Machiel van Frankenhuijsen, *$p$-adic fractal strings of
  arbitrary rational dimensions and Cantor strings*, arXiv:2012.11535 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib

namespace AbsoluteValue

section Restriction

variable {K L S : Type*} [CommSemiring K] [Semiring L] [Algebra K L] [FaithfulSMul K L]
  [Semiring S] [PartialOrder S]

/-- Equivalence of absolute values descends to restrictions along a faithful `K`-algebra structure
map. -/
theorem IsEquiv.under {v w : AbsoluteValue L S} (h : v.IsEquiv w) :
    (v.under K).IsEquiv (w.under K) := fun x y ↦ by
  simpa only [_root_.AbsoluteValue.under_apply] using h (algebraMap K L x) (algebraMap K L y)

/-- If `v` lies over `v₀`, `w` lies over `w₀`, and `v` is equivalent to `w`, then `v₀` is
equivalent to `w₀`. -/
theorem IsEquiv.of_liesOver {v w : AbsoluteValue L S} {v₀ w₀ : AbsoluteValue K S}
    [v.LiesOver v₀] [w.LiesOver w₀] (h : v.IsEquiv w) : v₀.IsEquiv w₀ := by
  rw [_root_.AbsoluteValue.over_def v v₀, _root_.AbsoluteValue.over_def w w₀]
  exact IsEquiv.under h

end Restriction

section UnitBallRing

variable {R : Type*} [Ring R] [Nontrivial R]

/-- Equivalent nonarchimedean absolute values on a nontrivial ring share the same closed unit-ball
subring. -/
theorem IsEquiv.unitBallSubring_eq {v w : AbsoluteValue R ℝ} (h : v.IsEquiv w)
    (hv : IsNonarchimedean v) (hw : IsNonarchimedean w) :
    IsNonarchimedean.unitBallSubring hv = IsNonarchimedean.unitBallSubring hw := by
  ext x
  simp only [IsNonarchimedean.mem_unitBallSubring_iff]
  exact h.le_one_iff

end UnitBallRing

section OpenUnitBallHelper

variable {R : Type*} [CommRing R]

private lemma heq_ideal_of_subring_eq {S₁ S₂ : Subring R} (hS : S₁ = S₂)
    {I₁ : Ideal S₁} {I₂ : Ideal S₂}
    (hmem : ∀ x : R, (∃ hx : x ∈ S₁, (⟨x, hx⟩ : S₁) ∈ I₁) ↔
      (∃ hx : x ∈ S₂, (⟨x, hx⟩ : S₂) ∈ I₂)) :
    HEq I₁ I₂ := by
  subst hS
  rw [heq_eq_eq]
  ext ⟨x, hx⟩
  exact ⟨fun h ↦ ((hmem x).mp ⟨hx, h⟩).2, fun h ↦ ((hmem x).mpr ⟨hx, h⟩).2⟩

end OpenUnitBallHelper

section OpenUnitBallCommRing

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Equivalent nonarchimedean absolute values on a nontrivial commutative ring determine the same
open unit-ball subset of `R`. -/
theorem IsEquiv.image_val_openUnitBallIdeal_eq {v w : AbsoluteValue R ℝ} (h : v.IsEquiv w)
    (hv : IsNonarchimedean v) (hw : IsNonarchimedean w) :
    Subtype.val ''
        (IsNonarchimedean.openUnitBallIdeal hv : Set (IsNonarchimedean.unitBallSubring hv)) =
      Subtype.val ''
        (IsNonarchimedean.openUnitBallIdeal hw : Set (IsNonarchimedean.unitBallSubring hw)) := by
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, IsNonarchimedean.mem_openUnitBallIdeal_iff,
    Subtype.exists, IsNonarchimedean.mem_unitBallSubring_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, _, hy, rfl⟩
    exact ⟨y, (h.lt_one_iff.mp hy).le, h.lt_one_iff.mp hy, Eq.refl y⟩
  · rintro ⟨y, _, hy, rfl⟩
    exact ⟨y, (h.lt_one_iff.mpr hy).le, h.lt_one_iff.mpr hy, Eq.refl y⟩

/-- Equivalent nonarchimedean absolute values on a nontrivial commutative ring have heterogeneously
equal open unit-ball ideals along `PaperLib.AbsoluteValue.IsEquiv.unitBallSubring_eq`. -/
theorem IsEquiv.openUnitBallIdeal_heq {v w : AbsoluteValue R ℝ} (h : v.IsEquiv w)
    (hv : IsNonarchimedean v) (hw : IsNonarchimedean w) :
    HEq (IsNonarchimedean.openUnitBallIdeal hv) (IsNonarchimedean.openUnitBallIdeal hw) := by
  refine heq_ideal_of_subring_eq (IsEquiv.unitBallSubring_eq h hv hw) fun x ↦ ?_
  simp only [IsNonarchimedean.mem_unitBallSubring_iff, IsNonarchimedean.mem_openUnitBallIdeal_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨(h.lt_one_iff.mp hx).le, h.lt_one_iff.mp hx⟩,
    fun ⟨_, hx⟩ ↦ ⟨(h.lt_one_iff.mpr hx).le, h.lt_one_iff.mpr hx⟩⟩

end OpenUnitBallCommRing

section FieldEquiv

variable {F : Type*} [Field F]

/-- Equivalent nonarchimedean absolute values on a field determine the same valuation subring. -/
theorem IsEquiv.toValuationSubring_eq {v w : AbsoluteValue F ℝ} (h : v.IsEquiv w)
    (hv : IsNonarchimedean v) (hw : IsNonarchimedean w) :
    IsNonarchimedean.toValuationSubring hv = IsNonarchimedean.toValuationSubring hw := by
  ext x
  simp only [IsNonarchimedean.mem_toValuationSubring_iff]
  exact h.le_one_iff

/-- For a nontrivial real-valued absolute value `v` on a field `F`, two real exponents yield
pointwise equal powers of `v` if and only if the exponents are equal. -/
theorem rpow_eq_rpow_iff {v : AbsoluteValue F ℝ} (hv : v.IsNontrivial) {c c' : ℝ} :
    (∀ x : F, v x ^ c = v x ^ c') ↔ c = c' := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  obtain ⟨x, hx₀, hx₁⟩ := hv
  exact (Real.rpow_right_inj (v.pos hx₀) hx₁).mp (h x)

/-- If `v` and `w` are equivalent real-valued absolute values on a field `F` and `v` is nontrivial,
there exists a unique positive real exponent `c > 0` such that `v x ^ c = w x` for all `x : F`. -/
theorem IsEquiv.existsUnique_rpow_eq {v w : AbsoluteValue F ℝ} (hv : v.IsNontrivial)
    (h : v.IsEquiv w) :
    ∃! c : ℝ, 0 < c ∧ ∀ x : F, v x ^ c = w x := by
  obtain ⟨c, hc, hcw⟩ := _root_.AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  refine ⟨c, ⟨hc, congrFun hcw⟩, fun c' ⟨_, hcw'⟩ ↦ ?_⟩
  exact (rpow_eq_rpow_iff hv).mp fun x ↦ (hcw' x).trans (congrFun hcw x).symm

/-- The unique positive real scaling exponent `c > 0` satisfying `v x ^ c = w x` for equivalent
real-valued absolute values `v, w` on a field `F` with `v` nontrivial. -/
noncomputable def IsEquiv.exponent {v w : AbsoluteValue F ℝ} (hv : v.IsNontrivial)
    (h : v.IsEquiv w) : ℝ :=
  (IsEquiv.existsUnique_rpow_eq hv h).choose

/-- Definition of `PaperLib.AbsoluteValue.IsEquiv.exponent` as the unique witness of
`PaperLib.AbsoluteValue.IsEquiv.existsUnique_rpow_eq`. -/
theorem IsEquiv.exponent_def {v w : AbsoluteValue F ℝ} (hv : v.IsNontrivial) (h : v.IsEquiv w) :
    IsEquiv.exponent hv h = (IsEquiv.existsUnique_rpow_eq hv h).choose := by
  rfl

/-- Positivity of the scaling exponent `IsEquiv.exponent hv h`. -/
theorem IsEquiv.exponent_pos {v w : AbsoluteValue F ℝ} (hv : v.IsNontrivial) (h : v.IsEquiv w) :
    0 < IsEquiv.exponent hv h :=
  (IsEquiv.existsUnique_rpow_eq hv h).choose_spec.1.1

/-- Pointwise scaling formula `v x ^ IsEquiv.exponent hv h = w x`. -/
@[simp, grind =]
theorem IsEquiv.rpow_exponent_apply {v w : AbsoluteValue F ℝ} (hv : v.IsNontrivial)
    (h : v.IsEquiv w) (x : F) : v x ^ IsEquiv.exponent hv h = w x :=
  (IsEquiv.existsUnique_rpow_eq hv h).choose_spec.1.2 x

/-- Uniqueness of the scaling exponent `IsEquiv.exponent hv h`. -/
theorem IsEquiv.exponent_unique {v w : AbsoluteValue F ℝ} (hv : v.IsNontrivial)
    (h : v.IsEquiv w) {c : ℝ} (hcw : ∀ x : F, v x ^ c = w x) :
    c = IsEquiv.exponent hv h :=
  (rpow_eq_rpow_iff hv).mp fun x ↦ (hcw x).trans (IsEquiv.rpow_exponent_apply hv h x).symm

end FieldEquiv

section WeakApproximation

variable {F : Type*} [Field F]

/-- **Unconditional weak approximation for places restricting to standard absolute values on `ℚ`**:
given a finite set `S` of real-valued absolute values on a field `F` each agreeing on `ℕ` with a
standard absolute value on `ℚ`, every member of `S` is nontrivial, equivalent members of `S` are
equal, and every target family on `S` can be simultaneously approximated within any `ε > 0`. -/
theorem isNontrivial_and_eq_and_exists_forall_apply_sub_lt_of_isStandard
    (S : Finset (AbsoluteValue F ℝ))
    (hstd : ∀ v ∈ S,
      ∃ a : AbsoluteValue ℚ ℝ, _root_.Rat.AbsoluteValue.IsStandard a ∧ ∀ n : ℕ, v n = a n) :
    (∀ v ∈ S, v.IsNontrivial) ∧
      (∀ v ∈ S, ∀ w ∈ S, v.IsEquiv w → v = w) ∧
      ∀ (t : AbsoluteValue F ℝ → F) {ε : ℝ}, 0 < ε → ∃ x : F, ∀ v ∈ S, v (x - t v) < ε := by
  have hS : ∀ v ∈ S, v.IsNontrivial := fun v hv ↦ by
    obtain ⟨a, ha, hva⟩ := hstd v hv
    exact _root_.AbsoluteValue.isNontrivial_of_forall_natCast_eq ha.isNontrivial hva
  have hS' : ∀ v ∈ S, ∀ w ∈ S, v.IsEquiv w → v = w := fun v hv w hw hvw ↦ by
    obtain ⟨a, ha, hva⟩ := hstd v hv
    obtain ⟨b, hb, hwb⟩ := hstd w hw
    exact hvw.eq_of_isStandard ha hb hva hwb
  exact ⟨hS, hS', fun t _ hε ↦ TauCeti.exists_forall_apply_sub_lt S hS hS' t hε⟩

/-- Simultaneous weak approximation for a finite set `S` of real-valued absolute values on `F`
agreeing on `ℕ` with standard absolute values on `ℚ`. -/
theorem exists_forall_apply_sub_lt_of_isStandard (S : Finset (AbsoluteValue F ℝ))
    (hstd : ∀ v ∈ S,
      ∃ a : AbsoluteValue ℚ ℝ, _root_.Rat.AbsoluteValue.IsStandard a ∧ ∀ n : ℕ, v n = a n)
    (t : AbsoluteValue F ℝ → F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : F, ∀ v ∈ S, v (x - t v) < ε :=
  (isNontrivial_and_eq_and_exists_forall_apply_sub_lt_of_isStandard S hstd).2.2 t hε

/-- **Nonzero simultaneous weak approximation**: for a finite set `S` of nontrivial real-valued
absolute values on `F` in which equivalent absolute values are equal, every target family `t` can be
simultaneously approximated within any `ε > 0` by a nonzero element `x ≠ 0` of `F`. -/
theorem exists_ne_zero_forall_apply_sub_lt (S : Finset (AbsoluteValue F ℝ))
    (hS : ∀ v ∈ S, v.IsNontrivial) (hS' : ∀ v ∈ S, ∀ w ∈ S, v.IsEquiv w → v = w)
    (t : AbsoluteValue F ℝ → F) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : F, x ≠ 0 ∧ ∀ v ∈ S, v (x - t v) < ε := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨1, one_ne_zero, by simp⟩
  · by_cases ht₀ : t v₀ = 0
    · obtain ⟨z, hz₀, hz₁⟩ := (hS v₀ hv₀).exists_abv_lt_one
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2) hz₁
      let y : F := z ^ n
      have hy₀ : y ≠ 0 := pow_ne_zero n hz₀
      have hy_pos : 0 < v₀ y := v₀.pos hy₀
      have hy_lt : v₀ y < ε / 2 := by simpa only [y, v₀.map_pow] using hn
      let t' : AbsoluteValue F ℝ → F := fun v ↦ if v = v₀ then y else t v
      let η : ℝ := min (ε / 2) (v₀ y)
      have hη : 0 < η := lt_min (by positivity) hy_pos
      obtain ⟨x, hx⟩ := TauCeti.exists_forall_apply_sub_lt S hS hS' t' hη
      refine ⟨x, ?_, fun v hv ↦ ?_⟩
      · rintro rfl
        have hx₀ := hx v₀ hv₀
        simp only [t', ↓reduceIte, zero_sub, v₀.map_neg] at hx₀
        exact (hx₀.trans_le (min_le_right _ _)).false
      · by_cases hv_eq : v = v₀
        · subst hv_eq
          have hx₀ := (hx v hv).trans_le (min_le_left _ _)
          simp only [t', ↓reduceIte] at hx₀
          rw [ht₀, sub_zero]
          calc
            v x = v (x - y + y) := by ring_nf
            _ ≤ v (x - y) + v y := v.add_le _ _
            _ < ε / 2 + ε / 2 := add_lt_add hx₀ hy_lt
            _ = ε := add_halves ε
        · have hxv := (hx v hv).trans_le (min_le_left _ _)
          simp only [t', hv_eq, ↓reduceIte] at hxv
          linarith
    · let η : ℝ := min ε (v₀ (t v₀))
      have hη : 0 < η := lt_min hε (v₀.pos ht₀)
      obtain ⟨x, hx⟩ := TauCeti.exists_forall_apply_sub_lt S hS hS' t hη
      refine ⟨x, ?_, fun v hv ↦ (hx v hv).trans_le (min_le_left _ _)⟩
      rintro rfl
      have hx₀ := (hx v₀ hv₀).trans_le (min_le_right _ _)
      rw [zero_sub, v₀.map_neg] at hx₀
      exact hx₀.false

/-- **Simultaneous small-and-large separation**: given disjoint subsets `S_small, S_large ⊆ S` of a
finite set `S` of nontrivial real-valued absolute values on `F` in which equivalent absolute values
are equal, for every `δ > 0` and every `M : ℝ` there exists `x : F` with `v x < δ` on `S_small` and
`M < v x` on `S_large`. -/
theorem exists_forall_lt_and_forall_gt (S S_small S_large : Finset (AbsoluteValue F ℝ))
    (hS : ∀ v ∈ S, v.IsNontrivial) (hS' : ∀ v ∈ S, ∀ w ∈ S, v.IsEquiv w → v = w)
    (hsmall : S_small ⊆ S) (hlarge : S_large ⊆ S) (hdisj : Disjoint S_small S_large)
    {δ : ℝ} (hδ : 0 < δ) (M : ℝ) :
    ∃ x : F, (∀ v ∈ S_small, v x < δ) ∧ (∀ v ∈ S_large, M < v x) := by
  classical
  let B : ℝ := max M 0 + 1
  have hex : ∀ v : AbsoluteValue F ℝ, v ∈ S_large → ∃ z : F, B + 1 < v z := by
    intro v hv
    obtain ⟨y, hy⟩ := (hS v (hlarge hv)).exists_abv_gt_one
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B + 1) hy
    exact ⟨y ^ n, by simpa only [v.map_pow] using hn⟩
  let t : AbsoluteValue F ℝ → F := fun v ↦
    if hv : v ∈ S_large then (hex v hv).choose else 0
  let ε : ℝ := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  obtain ⟨x, hx⟩ := TauCeti.exists_forall_apply_sub_lt S hS hS' t hε
  refine ⟨x, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hnot : v ∉ S_large := Finset.disjoint_left.mp hdisj hv
    have hxv := (hx v (hsmall hv)).trans_le (min_le_left _ _)
    simpa only [t, hnot, ↓reduceDIte, sub_zero] using hxv
  · have hxv : v (x - (hex v hv).choose) < 1 := by
      have h1 := (hx v (hlarge hv)).trans_le (min_le_right _ _)
      simpa only [t, hv, ↓reduceDIte] using h1
    have hzv : B + 1 < v (hex v hv).choose := (hex v hv).choose_spec
    have htri : v (hex v hv).choose ≤ v ((hex v hv).choose - x) + v x := by
      calc
        v (hex v hv).choose = v ((hex v hv).choose - x + x) := by ring_nf
        _ ≤ v ((hex v hv).choose - x) + v x := v.add_le _ _
    rw [v.map_sub] at htri
    have hM_le : M < B := by
      dsimp [B]
      linarith [le_max_left M 0]
    linarith

end WeakApproximation

end AbsoluteValue

namespace Rat.AbsoluteValue

section

open _root_.Rat.AbsoluteValue (real padic IsStandard equiv_real_or_padic equiv_padic_of_bounded
  not_real_isEquiv_padic padic_eq_padicNorm not_isNonarchimedean_real)

/-- The trivial absolute value on `ℚ` is not standard. -/
theorem not_isStandard_trivial : ¬ IsStandard .trivial := by
  intro h
  have hnt := h.isNontrivial
  rw [_root_.AbsoluteValue.isNontrivial_iff_ne_trivial] at hnt
  exact hnt rfl

/-- Domain-authentic non-vacuity and non-tautology witness for `Rat.AbsoluteValue.IsStandard`:
`real` is standard whereas `.trivial` is not standard. -/
theorem exists_isStandard_and_not_isStandard :
    (∃ a : AbsoluteValue ℚ ℝ, IsStandard a) ∧ (∃ a : AbsoluteValue ℚ ℝ, ¬ IsStandard a) :=
  ⟨⟨real, _root_.Rat.AbsoluteValue.IsStandard.real⟩, ⟨.trivial, not_isStandard_trivial⟩⟩

/-- Two `p`-adic absolute values on `ℚ` are equivalent if and only if their primes are equal. -/
@[simp, grind =]
theorem padic_isEquiv_padic_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (padic p).IsEquiv (padic q) ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .rfl⟩
  have hlt : padic q (p : ℚ) < 1 := by
    refine h.lt_one_iff.mp ?_
    rw [padic_eq_padicNorm]
    exact_mod_cast (padicNorm.nat_lt_one_iff p).mpr dvd_rfl
  rw [padic_eq_padicNorm] at hlt
  have hdvd := (padicNorm.nat_lt_one_iff p).mp (by exact_mod_cast hlt)
  exact ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hdvd).symm

/-- Two `p`-adic absolute values on `ℚ` are equal if and only if their primes are equal. -/
@[simp, grind =]
theorem padic_eq_padic_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    padic p = padic q ↔ p = q := by
  refine ⟨fun h ↦ (padic_isEquiv_padic_iff p q).mp ?_, fun h ↦ ?_⟩
  · exact h ▸ .rfl
  · subst h
    rfl

/-- A standard absolute value on `ℚ` is nonarchimedean if and only if it is `padic p` for some
prime `p`. -/
theorem IsStandard.isNonarchimedean_iff {a : AbsoluteValue ℚ ℝ} (ha : IsStandard a) :
    IsNonarchimedean a ↔ ∃ (p : ℕ) (_ : Fact p.Prime), a = padic p := by
  rcases _root_.Rat.AbsoluteValue.isStandard_iff.mp ha with rfl | ⟨p, hp, rfl⟩
  · refine ⟨fun h ↦ (not_isNonarchimedean_real h).elim, fun ⟨p, _, h⟩ ↦ ?_⟩
    exact (not_real_isEquiv_padic p (h ▸ .rfl)).elim
  · exact ⟨fun _ ↦ ⟨p, hp, rfl⟩, fun _ ↦ isNonarchimedean_padic p⟩

/-- A standard absolute value on `ℚ` is archimedean (`¬ IsNonarchimedean`) if and only if it is the
Euclidean absolute value `real`. -/
theorem IsStandard.not_isNonarchimedean_iff {a : AbsoluteValue ℚ ℝ} (ha : IsStandard a) :
    ¬ IsNonarchimedean a ↔ a = real := by
  rcases _root_.Rat.AbsoluteValue.isStandard_iff.mp ha with rfl | ⟨p, _, rfl⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ not_isNonarchimedean_real⟩
  · refine ⟨fun h ↦ (h (isNonarchimedean_padic p)).elim, fun h ↦ ?_⟩
    exact (not_real_isEquiv_padic p (h.symm ▸ .rfl)).elim

/-- **Ostrowski's canonical representative theorem**: every nontrivial real-valued absolute value
`v` on `ℚ` is equivalent to a unique standard absolute value on `ℚ`. -/
theorem existsUnique_isStandard_isEquiv {v : AbsoluteValue ℚ ℝ} (hv : v.IsNontrivial) :
    ∃! a : AbsoluteValue ℚ ℝ, IsStandard a ∧ v.IsEquiv a := by
  rcases equiv_real_or_padic v hv with hreal | ⟨p, ⟨hp, hpadic⟩, _⟩
  · refine ⟨real, ⟨_root_.Rat.AbsoluteValue.IsStandard.real, hreal⟩, fun b ⟨hb, hvb⟩ ↦ ?_⟩
    exact hb.eq_of_isEquiv _root_.Rat.AbsoluteValue.IsStandard.real (hvb.symm.trans hreal)
  · refine ⟨padic p, ⟨_root_.Rat.AbsoluteValue.IsStandard.padic p, hpadic⟩, fun b ⟨hb, hvb⟩ ↦ ?_⟩
    exact hb.eq_of_isEquiv (_root_.Rat.AbsoluteValue.IsStandard.padic p) (hvb.symm.trans hpadic)

/-- The unique standard Ostrowski representative equivalent to a nontrivial real-valued absolute
value `v` on `ℚ`. -/
noncomputable def standardRepr (v : AbsoluteValue ℚ ℝ) (hv : v.IsNontrivial) :
    AbsoluteValue ℚ ℝ :=
  (existsUnique_isStandard_isEquiv hv).choose

/-- Definition of `PaperLib.Rat.AbsoluteValue.standardRepr` as the unique witness of
`PaperLib.Rat.AbsoluteValue.existsUnique_isStandard_isEquiv`. -/
theorem standardRepr_def (v : AbsoluteValue ℚ ℝ) (hv : v.IsNontrivial) :
    standardRepr v hv = (existsUnique_isStandard_isEquiv hv).choose := by
  rfl

/-- `standardRepr v hv` is a standard absolute value on `ℚ`. -/
theorem isStandard_standardRepr (v : AbsoluteValue ℚ ℝ) (hv : v.IsNontrivial) :
    IsStandard (standardRepr v hv) :=
  (existsUnique_isStandard_isEquiv hv).choose_spec.1.1

/-- Every nontrivial absolute value `v` on `ℚ` is equivalent to `standardRepr v hv`. -/
theorem isEquiv_standardRepr (v : AbsoluteValue ℚ ℝ) (hv : v.IsNontrivial) :
    v.IsEquiv (standardRepr v hv) :=
  (existsUnique_isStandard_isEquiv hv).choose_spec.1.2

/-- Uniqueness of `standardRepr v hv`: any standard absolute value equivalent to `v` equals
`standardRepr v hv`. -/
theorem standardRepr_eq_of_isStandard_isEquiv {v a : AbsoluteValue ℚ ℝ} (hv : v.IsNontrivial)
    (ha : IsStandard a) (hva : v.IsEquiv a) : standardRepr v hv = a :=
  ((existsUnique_isStandard_isEquiv hv).choose_spec.2 a ⟨ha, hva⟩).symm

/-- **Exact power parameterization of nonarchimedean absolute values on `ℚ`**: every nontrivial
nonarchimedean absolute value `v : AbsoluteValue ℚ ℝ` is uniquely of the form `x ↦ padic p x ^ t`
for a unique prime `p` and a unique real exponent `t > 0`. -/
theorem existsUnique_prime_rpow_padic {v : AbsoluteValue ℚ ℝ} (hv : v.IsNontrivial)
    (hna : IsNonarchimedean v) :
    ∃! p : ℕ, ∃ (_ : Fact p.Prime), ∃! t : ℝ, 0 < t ∧ ∀ x : ℚ, v x = padic p x ^ t := by
  have hbdd : ∀ n : ℕ, v n ≤ 1 :=
    _root_.AbsoluteValue.isNonarchimedean_iff_forall_natCast_le_one.mp hna
  obtain ⟨p, ⟨hp, hvp⟩, hp_uniq⟩ := equiv_padic_of_bounded hv hbdd
  have hpadic_nt : (padic p).IsNontrivial :=
    (_root_.Rat.AbsoluteValue.IsStandard.padic p).isNontrivial
  have hex_t : ∃! t : ℝ, 0 < t ∧ ∀ x : ℚ, v x = padic p x ^ t := by
    obtain ⟨t, ⟨ht, htv⟩, ht_uniq⟩ :=
      AbsoluteValue.IsEquiv.existsUnique_rpow_eq hpadic_nt hvp.symm
    exact ⟨t, ⟨ht, fun x ↦ (htv x).symm⟩,
      fun t' ⟨ht', htv'⟩ ↦ ht_uniq t' ⟨ht', fun x ↦ (htv' x).symm⟩⟩
  refine ⟨p, ⟨hp, hex_t⟩, fun q ⟨hq, t, ⟨ht, htv⟩, _⟩ ↦ ?_⟩
  have hvq : v.IsEquiv (padic q) :=
    (_root_.AbsoluteValue.isEquiv_iff_exists_rpow_eq.mpr
      ⟨t, ht, funext fun x ↦ (htv x).symm⟩).symm
  exact hp_uniq q ⟨hq, hvq⟩

/-- Bundled `nonarchRpow` form of the exact power parameterization of nontrivial nonarchimedean
absolute values on `ℚ`. -/
theorem existsUnique_prime_nonarchRpow_padic {v : AbsoluteValue ℚ ℝ} (hv : v.IsNontrivial)
    (hna : IsNonarchimedean v) :
    ∃! p : ℕ, ∃ (_ : Fact p.Prime), ∃! t : ℝ, ∃ ht : 0 < t,
      v = (padic p).nonarchRpow (isNonarchimedean_padic p) ht := by
  obtain ⟨p, ⟨hp, ⟨t, ⟨ht, htv⟩, ht_uniq⟩⟩, hp_uniq⟩ := existsUnique_prime_rpow_padic hv hna
  refine ⟨p, ⟨hp, ⟨t, ⟨ht, _root_.AbsoluteValue.ext fun x ↦ by simp [htv x]⟩,
    fun t' ⟨ht', htv'⟩ ↦ ht_uniq t' ⟨ht', fun x ↦ by simpa using congrArg (· x) htv'⟩⟩⟩,
    fun q ⟨hq, t', ⟨ht', htv'⟩, _⟩ ↦ ?_⟩
  have hvq : v.IsEquiv (padic q) := by
    rw [htv']
    exact ((padic q).isEquiv_nonarchRpow (isNonarchimedean_padic q) ht').symm
  have hpadic_q : (padic q).IsNontrivial :=
    (_root_.Rat.AbsoluteValue.IsStandard.padic q).isNontrivial
  refine hp_uniq q ⟨hq, ?_⟩
  obtain ⟨s, ⟨hs, hsv⟩, hs_uniq⟩ := AbsoluteValue.IsEquiv.existsUnique_rpow_eq hpadic_q hvq.symm
  exact ⟨s, ⟨hs, fun x ↦ (hsv x).symm⟩,
    fun s' ⟨hs', hsv'⟩ ↦ hs_uniq s' ⟨hs', fun x ↦ (hsv' x).symm⟩⟩

/-- **Exact power parameterization of archimedean absolute values on `ℚ`**: every nontrivial
archimedean (`¬ IsNonarchimedean`) absolute value `v : AbsoluteValue ℚ ℝ` is uniquely of the form
`x ↦ real x ^ t` for a unique real exponent `t ∈ (0, 1]`. -/
theorem existsUnique_rpow_real {v : AbsoluteValue ℚ ℝ} (hv : v.IsNontrivial)
    (harch : ¬ IsNonarchimedean v) :
    ∃! t : ℝ, (0 < t ∧ t ≤ 1) ∧ ∀ x : ℚ, v x = real x ^ t := by
  have hstd_na : ¬ IsNonarchimedean (standardRepr v hv) :=
    mt (_root_.AbsoluteValue.IsEquiv.isNonarchimedean_iff (isEquiv_standardRepr v hv)).mpr harch
  have hstd_eq : standardRepr v hv = real :=
    (IsStandard.not_isNonarchimedean_iff (isStandard_standardRepr v hv)).mp hstd_na
  have hv_real : v.IsEquiv real := hstd_eq ▸ isEquiv_standardRepr v hv
  obtain ⟨t, ⟨ht, htv⟩, ht_uniq⟩ :=
    AbsoluteValue.IsEquiv.existsUnique_rpow_eq
      _root_.Rat.AbsoluteValue.IsStandard.real.isNontrivial hv_real.symm
  have ht₁ : t ≤ 1 :=
    (exists_absoluteValue_real_rpow_iff_le_one ht).mp ⟨v, fun x ↦ (htv x).symm⟩
  exact ⟨t, ⟨⟨ht, ht₁⟩, fun x ↦ (htv x).symm⟩,
    fun t' ⟨⟨ht'₀, _⟩, htv'⟩ ↦ ht_uniq t' ⟨ht'₀, fun x ↦ (htv' x).symm⟩⟩

/-- Bundled `PaperLib.AbsoluteValue.rpow` form of the exact power parameterization of nontrivial
archimedean absolute values on `ℚ`. -/
theorem existsUnique_real_rpow_eq {v : AbsoluteValue ℚ ℝ} (hv : v.IsNontrivial)
    (harch : ¬ IsNonarchimedean v) :
    ∃! t : ℝ, ∃ (ht₀ : 0 < t) (ht₁ : t ≤ 1), v = AbsoluteValue.rpow real ht₀ ht₁ := by
  obtain ⟨t, ⟨⟨ht₀, ht₁⟩, htv⟩, ht_uniq⟩ := existsUnique_rpow_real hv harch
  exact ⟨t, ⟨ht₀, ht₁, _root_.AbsoluteValue.ext fun x ↦ by simp [htv x]⟩,
    fun t' ⟨ht'₀, ht'₁, htv'⟩ ↦
      ht_uniq t' ⟨⟨ht'₀, ht'₁⟩, fun x ↦ by simpa using congrArg (· x) htv'⟩⟩

/-- Concrete three-place simultaneous rational witness for weak approximation across the Euclidean,
`2`-adic, and `3`-adic absolute values on `ℚ`. -/
theorem exists_sub_lt_real_padic_two_padic_three :
    ∃ q : ℚ, real (q - 1) < 1 / 10 ∧ padic 2 q < 1 / 10 ∧ padic 3 (q - 2) < 1 / 10 := by
  classical
  let S : Finset (AbsoluteValue ℚ ℝ) := {real, padic 2, padic 3}
  have hstd : ∀ v ∈ S, IsStandard v := by
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact _root_.Rat.AbsoluteValue.IsStandard.real
    · exact _root_.Rat.AbsoluteValue.IsStandard.padic 2
    · exact _root_.Rat.AbsoluteValue.IsStandard.padic 3
  let t : AbsoluteValue ℚ ℝ → ℚ := fun v ↦
    if v = real then 1 else if v = padic 2 then 0 else 2
  obtain ⟨q, hq⟩ := TauCeti.exists_forall_apply_sub_lt S
    (fun v hv ↦ (hstd v hv).isNontrivial)
    (fun v hv w hw hvw ↦ (hstd v hv).eq_of_isEquiv (hstd w hw) hvw)
    t (by norm_num : (0 : ℝ) < 1 / 10)
  have hne_r2 : real ≠ padic 2 := fun h ↦ not_real_isEquiv_padic 2 (h ▸ .rfl)
  have hne_r3 : real ≠ padic 3 := fun h ↦ not_real_isEquiv_padic 3 (h ▸ .rfl)
  have hne_23 : padic 2 ≠ padic 3 := by
    rw [Ne, padic_eq_padic_iff]
    omega
  refine ⟨q, ?_, ?_, ?_⟩
  · have h1 := hq real (by simp [S])
    simpa only [t, ↓reduceIte] using h1
  · have h2 := hq (padic 2) (by simp [S])
    simpa only [t, hne_r2.symm, ↓reduceIte, sub_zero] using h2
  · have h3 := hq (padic 3) (by simp [S])
    simpa only [t, hne_r3.symm, hne_23.symm, ↓reduceIte] using h3

end

end Rat.AbsoluteValue

end PaperLib
