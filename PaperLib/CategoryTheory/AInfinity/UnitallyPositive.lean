module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.CohomologicalUnit
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Iso
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Unital
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Minimal
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Basic
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Transfer.Cohomology
public import TauCeti.Algebra.Module.GradedModule.Quotient

/-!
# Unital Homological Transfer and Unitally Positive Subalgebras

Strictly unital homological transfer for uncurved `A∞` algebras, unital cohomology contractions and
unital minimal models over fields, and unitally positive subalgebras `R · e ⊕ ⨁_{p > 0} A^p`
together with their functoriality and isomorphism preservation.

## Main declarations

* `TauCeti.AInfinityAlgebra.strictUnit_transfer`, `isStrictlyUnital_transferInclusion`,
  `isStrictlyUnital_transferProjection`, `TauCeti.AInfinityHom.IsStrictlyUnital.inverse`.
* `TauCeti.AInfinityAlgebra.cohomologyClass_strictUnit_ne_zero_iff_nontrivial`,
  `unitalCohomologyContraction`, `unitalMinimalModel`, `unitalMinimalModelInclusion`,
  `unitalMinimalModelProjection`.
* `TauCeti.AInfinityAlgebra.unitallyPositiveSubmodule`, `unitallyPositiveGrading`,
  `unitallyPositiveAlgebra`, `unitallyPositiveInclusion`,
  `TauCeti.AInfinityHom.IsStrictlyUnital.restrictUnitallyPositive`,
  `TauCeti.AInfinityHom.IsStrictlyUnital.isIso_restrictUnitallyPositive`.

## References

* Michael Wemyss, *The taming of 3-fold flops*, arXiv:2610.31079 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open scoped BigOperators DirectSum TensorProduct

namespace TauCeti

universe uR uA uB uC uH uK

/-! ### Section 1: Strictly unital homological transfer -/

namespace AInfinityAlgebra

open ReducedTensorWords

section UnitalTransfer

variable {R : Type uR} {A : Type uA} {H : Type uH} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup H] [Module R H] (𝒜 : AInfinityAlgebra R A) {GH : InternalGrading R H ℤ}
  {dH : Module.End R H} (c : LinearSpecialContraction 𝒜.differential dH)
  (hh : LinearMap.IsHomogeneous c.homotopy 𝒜.grading.piece 𝒜.grading.piece (-1))
  (hincl : LinearMap.IsHomogeneous c.incl GH.piece 𝒜.grading.piece 0)
  (hproj : LinearMap.IsHomogeneous c.proj 𝒜.grading.piece GH.piece 0) {eA : A} {eH : H}

private theorem proj_unit_eq (hi : c.incl eH = eA) : c.proj eA = eH := by
  rw [← hi, c.proj_incl_apply]

include hproj in
private theorem unit_mem_piece_zero (hA : 𝒜.StrictUnit eA) (hi : c.incl eH = eA) :
    eH ∈ GH.piece 0 := by
  rw [← 𝒜.proj_unit_eq c hi]; simpa only [add_zero] using hproj.map_mem hA.degree_zero

private noncomputable def transferUnitP (eA : A) : Submodule R (ReducedTensorWords R A) :=
  Submodule.span R {z | ∃ (n : {n : ℕ // 0 < n}) (x : Fin n.val → A), 2 ≤ n.val ∧
    (∃ k j : Fin n.val, k ≠ j ∧ x j = eA ∧ x k ∈ LinearMap.range c.homotopy ∧
      ∀ s : Fin n.val, k < s → x s ∈ LinearMap.range c.incl) ∧
    z = of R A n (PiTensorProduct.tprod R x)}

private noncomputable def transferUnitQ (eA : A) : Submodule R (ReducedTensorWords R A) :=
  Submodule.span R {z | (∃ y ∈ LinearMap.range c.homotopy, z = ofLetter R A y) ∨
    (∃ (n : {n : ℕ // 0 < n}) (x : Fin n.val →
      A), 2 ≤ n.val ∧ ((∀ s, x s ∈ LinearMap.range c.incl) ∨
      (∃ k, x k ∈ LinearMap.range c.homotopy ∧ ∀ s, k < s → x s ∈ LinearMap.range c.incl) ∨
      (∃ j, x j = eA)) ∧ z = of R A n (PiTensorProduct.tprod R x))}

private theorem homotopy_mem_transferUnitP_of_mem_transferUnitQ (hA : 𝒜.StrictUnit eA)
    (hi : c.incl eH = eA) {z : ReducedTensorWords R A} (hz : z ∈ 𝒜.transferUnitQ c eA) :
    c.reducedTensorWordsHomotopy (𝒜.grading.shift 1) z ∈ 𝒜.transferUnitP c eA := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
  | smul r _ _ hu => simpa only [map_smul] using Submodule.smul_mem _ r hu
  | mem _ hz =>
    rcases hz with ⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨n, x, hn, hx | ⟨k, hk, hs⟩ | ⟨j, hj⟩, rfl⟩
    · simp [c.reducedTensorWordsHomotopy_ofLetter, c.homotopy_homotopy_apply]
    · rw [c.reducedTensorWordsHomotopy_of_tprod]; refine Submodule.sum_mem _ fun m hm ↦ ?_
      obtain ⟨y, hy⟩ := hx ⟨m, Finset.mem_range.mp hm⟩
      rw [(PiTensorProduct.tprod R).map_coord_zero ⟨m, Finset.mem_range.mp hm⟩ (by simp [← hy]),
        map_zero]; exact Submodule.zero_mem _
    · rw [c.reducedTensorWordsHomotopy_of_tprod]; refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hm' : m < n.val := Finset.mem_range.mp hm; obtain ⟨a, ha⟩ := hk
      rcases lt_trichotomy m k.val with hmk | rfl | hmk
      · rw [(PiTensorProduct.tprod R).map_coord_zero k
          (by simp [show ¬ k.val < m by omega, show k.val ≠ m by omega, ← ha]), map_zero]
        exact Submodule.zero_mem _
      · rw [(PiTensorProduct.tprod R).map_coord_zero k (by simp [← ha]), map_zero]
        exact Submodule.zero_mem _
      · obtain ⟨y, hy⟩ := hs ⟨m, hm'⟩ (Fin.lt_def.mpr hmk)
        rw [(PiTensorProduct.tprod R).map_coord_zero ⟨m, hm'⟩ (by simp [← hy]), map_zero]
        exact Submodule.zero_mem _
    · rw [c.reducedTensorWordsHomotopy_of_tprod]; refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hm' : m < n.val := Finset.mem_range.mp hm
      rcases lt_trichotomy j.val m with hjm | hjm | hjm
      · set y : Fin n.val → A := fun i ↦ if i.val < m then (𝒜.grading.shift 1).koszulTwist 1 (x i)
          else if i.val = m then c.homotopy (x i) else c.incl (c.proj (x i))
        have hyj : y j = (-1 : R) • eA := by
          simp only [y, hjm, ite_true, hj, InternalGrading.koszulTwist_one_shift_one,
            LinearMap.neg_apply, 𝒜.grading.koszulTwist_apply_of_mem_zero hA.degree_zero,
            neg_one_smul]
        rw [show y = Function.update y j ((-1 : R) • eA) by rw [← hyj, Function.update_eq_self],
          (PiTensorProduct.tprod R).map_update_smul, map_smul]
        exact Submodule.smul_mem _ (-1 : R) (Submodule.subset_span ⟨n, _, hn,
          ⟨⟨m, hm'⟩, j, Fin.ne_of_val_ne hjm.ne', by simp, by
            rw [Function.update_of_ne (Fin.ne_of_val_ne hjm.ne')]; simp [y], fun s hs ↦ by
              have hms : m < s.val := hs
              rw [Function.update_of_ne (fun h ↦ by subst h; omega)]
              simp [y, show ¬ s.val < m by omega, show s.val ≠ m by omega]⟩, rfl⟩)
      · rw [(PiTensorProduct.tprod R).map_coord_zero j
          (by simp [hjm, hj, show c.homotopy eA = 0 by rw [← hi, c.homotopy_incl_apply]]), map_zero]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨n, _, hn, ⟨⟨m, hm'⟩, j, Fin.ne_of_val_ne hjm.ne,
          by simp [show ¬ j.val < m by omega, show j.val ≠ m by omega, hj, 𝒜.proj_unit_eq c hi, hi],
          by simp, fun s hs ↦ by
            have hms : m < s.val := hs
            simp [show ¬ s.val < m by omega, show s.val ≠ m by omega]⟩, rfl⟩

private theorem higherBarDifferential_of_tprod_mem_transferUnitQ_of_ge_three
    (hA : 𝒜.StrictUnit eA) {n : ℕ} (hn : 3 ≤ n) (x : Fin n → A) (j : Fin n) (hj : x j = eA)
    (h0 : j.val = 0 → of R A ⟨n - 1, by omega⟩
      (PiTensorProduct.tprod R fun i : Fin (n - 1) ↦ x ⟨i.val +
        1, by omega⟩) ∈ 𝒜.transferUnitQ c eA)
    (hlast : j.val + 1 = n → of R A ⟨n - 1, by omega⟩ (PiTensorProduct.tprod R fun i : Fin (n - 1) ↦
      (𝒜.grading.shift 1).koszulTwist 1 (x ⟨i.val, by omega⟩)) ∈ 𝒜.transferUnitQ c eA) :
    𝒜.higherBarDifferential (of R A ⟨n, by omega⟩ (PiTensorProduct.tprod R x)) ∈
      𝒜.transferUnitQ c eA := by
  set G := 𝒜.grading.shift 1
  rw [𝒜.isGradedCoderivation_higherBarDifferential.eq_of_letter_comp_eq
    (isGradedCoderivation_gradedCoderiv G 𝒜.higherTaylor 1) (𝒜.letter_comp_higherBarDifferential
      |>.trans (letter_comp_gradedCoderiv G 𝒜.higherTaylor 1).symm), gradedCoderiv_of_tprod]
  have hterm (p d) (hnot : ¬(d = 2 ∧ p ≤ j.val ∧ j.val < p + d)) :
      splice R (G.twistedTuple 1 x 0 p) 0 n p d (𝒜.higherTaylor (subword R x p d)) ∈
        𝒜.transferUnitQ c eA := by
    by_cases hfit : 0 < d ∧ p + d ≤ n
    swap; · rw [splice_eq_zero_of_not_fits R _ _ hfit]; exact Submodule.zero_mem _
    obtain ⟨hdpos, hpdn⟩ := hfit
    by_cases hd1 : d = 1
    · subst hd1; rw [subword_one R A x (by omega), ← LinearMap.comp_apply 𝒜.higherTaylor,
        𝒜.higherTaylor_comp_ofLetter, LinearMap.zero_apply, splice_zero]; exact Submodule.zero_mem _
    by_cases hjblk : p ≤ j.val ∧ j.val < p + d
    · rw [subword_eq_of_tprod R x hdpos hpdn, 𝒜.higherTaylor_of ⟨d, hdpos⟩ (by dsimp; omega),
        hA.taylor_of_tprod_eq_zero ⟨d, hdpos⟩ (fun h ↦ hnot ⟨h, hjblk.1, hjblk.2⟩) _
          ⟨⟨j.val - p, Nat.sub_lt_left_of_lt_add hjblk.1 hjblk.2⟩,
            by convert hj using 1; congr 1; exact Fin.ext (by dsimp; omega)⟩, splice_zero]
      exact Submodule.zero_mem _
    · have hdn : d < n := by by_contra hge; exact hjblk ⟨by omega, by omega⟩
      obtain ⟨y, ⟨m, hm⟩, hy⟩ := exists_splice_eq_of_tprod R (G.twistedTuple 1 x 0 p) hpdn
        (𝒜.higherTaylor (subword R x p d)) hjblk
      let r : R := if j.val < p then -1 else 1
      have hmy : y m = r • eA := by
        rw [hm]; by_cases hjp : j.val < p
        · rw [InternalGrading.twistedTuple_apply_of_mem_Ico _ _ _ _ _ _ ⟨by omega, by omega⟩]
          simp [r, hjp, hj, G, InternalGrading.koszulTwist_one_shift_one,
            𝒜.grading.koszulTwist_apply_of_mem_zero hA.degree_zero]
        · rw [InternalGrading.twistedTuple_apply_of_not_mem_Ico _ _ _ _ _ _ (by omega)]
          simp [r, hjp, hj]
      rw [hy, show y = Function.update y m (r • eA) by rw [← hmy, Function.update_eq_self],
        (PiTensorProduct.tprod R).map_update_smul, map_smul]
      exact Submodule.smul_mem _ r (Submodule.subset_span (Or.inr ⟨⟨n + 1 - d, by omega⟩,
        Function.update y m eA, by dsimp; omega, Or.inr (Or.inr ⟨m, by simp⟩), rfl⟩))
  have hcol (p : ℕ) (hp : p + 2 ≤ n) (a : A)
      (ha : a = if p < j.val then G.koszulTwist 1 (x ⟨p, by omega⟩) else x ⟨p + 1, by omega⟩)
      (hpj : p = j.val ∨ p + 1 = j.val) : splice R (G.twistedTuple 1 x 0 p) 0 n p 2 a =
        of R A ⟨n - 1, by omega⟩ (PiTensorProduct.tprod R fun i : Fin (n - 1) ↦
          if i.val < j.val then G.koszulTwist 1 (x ⟨i.val, by omega⟩) else x ⟨i.val +
            1, by omega⟩) := by
    rw [splice_eq_of_tprod R _ _ two_pos hp (by omega)]
    refine of_tprod_congr R A (by omega) (by omega) fun i ↦ ?_
    have hi_lt : i.val < n - 1 := i.isLt; simp only [Fin.val_cast]
    obtain hip | hip | hip := lt_trichotomy i.val p
    · simp only [hip, show i.val < j.val by omega, ↓reduceDIte, ↓reduceIte]
      rw [InternalGrading.twistedTuple_apply_of_mem_Ico _ _ _ _ _ _
        ⟨by dsimp; omega, by dsimp; omega⟩]; congr 2; exact Fin.ext (by dsimp; omega)
    · simp only [hip, lt_irrefl, ↓reduceDIte, ha]
    · simp only [show ¬i.val < p by omega, show i.val ≠ p by omega, show ¬i.val < j.val by omega,
        ↓reduceDIte, ↓reduceIte]
      rw [InternalGrading.twistedTuple_apply_of_not_mem_Ico _ _ _ _ _ _ (by dsimp; omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
  have hright (hjn : j.val + 1 < n) :
      splice R (G.twistedTuple 1 x 0 j.val) 0 n j.val 2 (𝒜.higherTaylor (subword R x j.val 2)) =
        of R A ⟨n - 1, by omega⟩ (PiTensorProduct.tprod R fun i : Fin (n - 1) ↦
          if i.val < j.val then G.koszulTwist 1 (x ⟨i.val, by omega⟩) else x ⟨i.val +
            1, by omega⟩) := by
    rw [show subword R x j.val 2 =
      of R A (2 : ℕ+) (PiTensorProduct.tprod R ![eA, x ⟨j.val + 1, hjn⟩])
        by rw [subword_eq_of_tprod R x two_pos (by omega)]
           exact of_tprod_congr R A two_pos rfl fun ⟨k, hk⟩ ↦ by
             rcases k with _ | _ | k <;> [simpa using hj; rfl; omega],
      𝒜.higherTaylor_of (2 : ℕ+) (by decide), hA.taylor_of_two_unit_left]
    exact hcol j.val (by omega) _ (by simp) (Or.inl rfl)
  have hleft (hj0 : 0 < j.val) :
      splice R (G.twistedTuple 1 x 0 (j.val - 1)) 0 n (j.val - 1) 2
          (𝒜.higherTaylor (subword R x (j.val - 1) 2)) =
        -of R A ⟨n - 1, by omega⟩ (PiTensorProduct.tprod R fun i : Fin (n - 1) ↦
          if i.val < j.val then G.koszulTwist 1 (x ⟨i.val, by omega⟩) else x ⟨i.val +
            1, by omega⟩) := by
    rw [show subword R x (j.val - 1) 2 =
          of R A (2 : ℕ+) (PiTensorProduct.tprod R ![x ⟨j.val - 1, by omega⟩, eA])
        by rw [subword_eq_of_tprod R x two_pos (by omega)]
           exact of_tprod_congr R A two_pos rfl fun ⟨k, hk⟩ ↦ by
             rcases k with _ | _ | k
             · rfl
             · exact (congrArg x (Fin.ext (show j.val - 1 + 1 = j.val by omega))).trans hj
             · omega,
      𝒜.higherTaylor_of (2 : ℕ+) (by decide), hA.taylor_of_two_unit_right,
      show 𝒜.grading.koszulTwist 1 (x ⟨j.val - 1, by omega⟩) =
          -G.koszulTwist 1 (x ⟨j.val - 1, by omega⟩) by
        simp [G, InternalGrading.koszulTwist_one_shift_one], splice_neg]
    exact congrArg Neg.neg (hcol (j.val - 1) (by omega) _ (by simp [show j.val -
      1 < j.val by omega])
      (Or.inr (by omega)))
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 2 < n + 1))]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun d hd ↦ Submodule.sum_mem _ fun p _ ↦
    hterm p d fun ⟨h, _, _⟩ ↦ (Finset.mem_erase.mp hd).1 h)
  by_cases hj0 : j.val = 0
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr j.isLt)]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p hp ↦
      hterm p 2 fun ⟨_, _, _⟩ ↦ (Finset.mem_erase.mp hp).1 (by omega))
    rw [hright (by omega)]; convert h0 hj0 using 3; funext i; simp [hj0]
  · by_cases hjn : j.val + 1 = n
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : j.val - 1 < n))]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p hp ↦ ?_)
      · rw [hleft (by omega)]; refine Submodule.neg_mem _ ?_
        convert hlast hjn using 3; funext i; simp [show i.val < j.val by omega]
      · by_cases hpj : p = j.val
        · rw [hpj, splice_eq_zero_of_not_fits R _ _ (by omega)]; exact Submodule.zero_mem _
        · have := (Finset.mem_erase.mp hp).1; exact hterm p 2 fun ⟨_, _, _⟩ ↦ by omega
    · have hpmem : j.val - 1 ∈ (Finset.range n).erase j.val :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr j.isLt),
        ← Finset.add_sum_erase _ _ hpmem, ← add_assoc, hright (by omega), hleft (by omega),
        add_neg_cancel, zero_add]
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      have := (Finset.mem_erase.mp hp).1; have := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      exact hterm p 2 fun ⟨_, _, _⟩ ↦ by omega

include hh hincl in
private theorem higherBarDifferential_mem_transferUnitQ_of_mem_transferUnitP
    (hA : 𝒜.StrictUnit eA) {z : ReducedTensorWords R A} (hz : z ∈ 𝒜.transferUnitP c eA) :
    𝒜.higherBarDifferential z ∈ 𝒜.transferUnitQ c eA := by
  have htw_h {x} : x ∈ LinearMap.range c.homotopy →
      𝒜.grading.koszulTwist 1 x ∈ LinearMap.range c.homotopy := fun ⟨a, ha⟩ ↦
    ⟨-𝒜.grading.koszulTwist 1 a, by rw [← ha]; simpa using (hh.koszulTwist_apply 1 a).symm⟩
  have htw_i {x} : x ∈ LinearMap.range c.incl →
      (𝒜.grading.shift 1).koszulTwist 1 x ∈ LinearMap.range c.incl := fun ⟨y, hy⟩ ↦
    ⟨(InternalGrading.shift GH 1).koszulTwist 1 y, by rw [← hy]; simpa using
      ((LinearMap.isHomogeneous_shift_piece_iff.2 hincl).koszulTwist_apply 1 y).symm⟩
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
  | smul r _ _ hu => simpa only [map_smul] using Submodule.smul_mem _ r hu
  | mem _ hz =>
    obtain ⟨⟨n, _⟩, x, hn2, ⟨k, j, hkj, hj, hk, hs⟩, rfl⟩ := hz
    by_cases hn3 : 3 ≤ n
    · have hkn : k.val < n := k.isLt
      refine 𝒜.higherBarDifferential_of_tprod_mem_transferUnitQ_of_ge_three c hA hn3 x j hj
        (fun hj0 ↦ ?_) (fun hjn ↦ ?_)
      · have hkpos : 0 < k.val := by by_contra h; exact hkj (Fin.ext (by omega))
        refine Submodule.subset_span (Or.inr ⟨⟨n - 1, by omega⟩, _, by dsimp; omega,
          Or.inr (Or.inl ⟨⟨k.val - 1, by dsimp; omega⟩, ?_, fun s hks ↦ ?_⟩), rfl⟩)
        · convert hk using 2; exact Fin.ext (by dsimp; omega)
        · have hks' : k.val - 1 < s.val := hks
          have hsn : s.val < n - 1 := s.isLt
          exact hs ⟨s.val + 1, by dsimp; omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      · have hklt : k.val < n - 1 := by by_contra h; exact hkj (Fin.ext (by omega))
        refine Submodule.subset_span (Or.inr ⟨⟨n - 1, by omega⟩, _, by dsimp; omega,
          Or.inr (Or.inl ⟨⟨k.val, hklt⟩, ?_, fun s hks ↦ ?_⟩), rfl⟩)
        · rw [InternalGrading.koszulTwist_one_shift_one, LinearMap.neg_apply]
          exact Submodule.neg_mem _ (htw_h (by convert hk using 2))
        · have hks' : k.val < s.val := hks
          have hsn : s.val < n - 1 := s.isLt
          exact htw_i (hs ⟨s.val, by dsimp; omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
    · have hn : n = 2 := by have : 2 ≤ n := hn2; omega
      subst hn; rw [show x = ![x 0, x 1] from funext fun i ↦ by fin_cases i <;> rfl]
      change 𝒜.higherBarDifferential
        (of R A (2 : ℕ+) (PiTensorProduct.tprod R ![x 0, x 1])) ∈ 𝒜.transferUnitQ c eA
      rw [higherBarDifferential_of_two]
      rcases j with ⟨jv, hjv⟩; rcases k with ⟨kv, hkv⟩
      change jv < 2 at hjv; change kv < 2 at hkv
      have hjk_val : kv ≠ jv := fun h ↦ hkj (Fin.ext h)
      interval_cases jv <;> interval_cases kv
      · exact absurd rfl hjk_val
      · rw [show x 0 = eA from hj, 𝒜.grading.koszulTwist_apply_of_mem_zero hA.degree_zero,
          hA.binary_left]; exact Submodule.subset_span (Or.inl ⟨_, hk, rfl⟩)
      · rw [show x 1 = eA from hj, hA.binary_right]
        exact Submodule.subset_span (Or.inl ⟨_, htw_h hk, rfl⟩)
      · exact absurd rfl hjk_val

include hh hincl hproj in
private theorem perturbationSeries_mem_transferUnitQ (hA : 𝒜.StrictUnit eA) (hi : c.incl eH = eA)
    {w : ReducedTensorWords R A} (hw : 𝒜.higherBarDifferential w ∈ 𝒜.transferUnitQ c eA) :
    (𝒜.barTensorTrick c hh hincl hproj).perturbationSeries 𝒜.higherBarDifferential w ∈
      𝒜.transferUnitQ c eA := by
  obtain ⟨N, hN⟩ := 𝒜.exists_pow_higherBarDifferential_comp_homotopy_eq_zero c
    (𝒜.higherBarDifferential w)
  have hN' : ((𝒜.higherBarDifferential * (𝒜.barTensorTrick c hh hincl hproj).homotopy) ^ N)
      (𝒜.higherBarDifferential w) = 0 := by
    simpa only [barTensorTrick_homotopy, Module.End.mul_eq_comp] using hN
  rw [LinearSpecialContraction.perturbationSeries_apply_eq_sum_of_pow_apply_eq_zero _ _
    (𝒜.isUnit_one_add_higherBarDifferential_mul_barTensorTrick_homotopy c hh hincl hproj) hN']
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  rw [𝒜.barTensorTrick_homotopy c hh hincl hproj]; clear hj hN hN'
  induction j with
  | zero => simpa using hw
  | succ _ ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.neg_apply, mul_apply_eq_comp]
    exact Submodule.neg_mem _ (𝒜.higherBarDifferential_mem_transferUnitQ_of_mem_transferUnitP
      c hh hincl hA (𝒜.homotopy_mem_transferUnitP_of_mem_transferUnitQ c hA hi ih))

include hh hincl hproj in
private theorem perturbationSeries_map_incl_mem_transferUnitQ (hA : 𝒜.StrictUnit eA)
    (hi : c.incl eH = eA) {n : ℕ} (y : Fin (n + 3) → H) (j : Fin (n + 3)) (hyj : y j = eH) :
    (𝒜.barTensorTrick c hh hincl hproj).perturbationSeries 𝒜.higherBarDifferential
      (of R A ⟨n + 3, by omega⟩ (PiTensorProduct.tprod R fun i ↦ c.incl (y i))) ∈
        𝒜.transferUnitQ c eA :=
  𝒜.perturbationSeries_mem_transferUnitQ c hh hincl hproj hA hi <|
    𝒜.higherBarDifferential_of_tprod_mem_transferUnitQ_of_ge_three c hA (by omega)
      (fun i ↦ c.incl (y i)) j (by simp [hyj, hi])
      (fun _ ↦ Submodule.subset_span (Or.inr ⟨⟨n + 3 - 1, by omega⟩, _, by dsimp; omega,
        Or.inl fun _ ↦ LinearMap.mem_range_self _ _, rfl⟩))
      (fun _ ↦ Submodule.subset_span (Or.inr ⟨⟨n + 3 - 1, by omega⟩, _, by dsimp; omega,
        Or.inl fun _ ↦ ⟨(InternalGrading.shift GH 1).koszulTwist 1 _, by simpa using
          ((LinearMap.isHomogeneous_shift_piece_iff.2 hincl).koszulTwist_apply 1 _).symm⟩, rfl⟩))

private theorem proj_letter_eq_zero_of_mem_transferUnitQ {z : ReducedTensorWords R A}
    (hz : z ∈ 𝒜.transferUnitQ c eA) : c.proj (letter R A z) = 0 := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hu hv => simp [map_add, hu, hv]
  | smul _ _ _ hu => simp [map_smul, hu]
  | mem _ hz =>
    rcases hz with ⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨n, _, hn, _, rfl⟩
    · rw [letter_ofLetter, c.proj_homotopy_apply]
    · rw [letter_of_of_ne_one R A (fun h ↦ by have := congrArg Subtype.val h; simp at this; omega),
        map_zero]

private theorem letter_eq_zero_of_mem_transferUnitP {z : ReducedTensorWords R A}
    (hz : z ∈ 𝒜.transferUnitP c eA) : letter R A z = 0 := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hu hv => simp [map_add, hu, hv]
  | smul _ _ _ hu => simp [map_smul, hu]
  | mem _ hz =>
    obtain ⟨m, _, hm, _, rfl⟩ := hz
    exact letter_of_of_ne_one R A
      (fun h ↦ by have := congrArg Subtype.val h; change m.val = 1 at this; omega) _

include hh hincl hproj in
/-- **Strictly unital homological transfer.** If `eA` is a strict unit of `𝒜` and `c.incl eH = eA`,
then `eH` is a strict unit of `𝒜.transfer c`. -/
theorem strictUnit_transfer (hA : 𝒜.StrictUnit eA) (hi : c.incl eH = eA) :
    (𝒜.transfer c hh hincl hproj).StrictUnit eH where
  degree_zero := by rw [transfer_grading]; exact 𝒜.unit_mem_piece_zero c hproj hA hi
  binary_left x := by rw [mul_transfer, hi, mul_apply, hA.binary_left, c.proj_incl_apply]
  binary_right x := by rw [mul_transfer, hi, mul_apply, hA.binary_right, c.proj_incl_apply]
  higher n hn x hx := by
    rcases n with _ | _ | _ | n
    · simp
    · obtain ⟨i, hxi⟩ := hx
      rw [show x = ![eH] from funext fun j ↦ by fin_cases i; fin_cases j; exact hxi,
        ← differential_apply, differential_transfer, ← 𝒜.proj_unit_eq c hi, ← c.proj_dM_apply,
        hA.differential_eq_zero, map_zero]
    · exact absurd rfl hn
    · obtain ⟨j, hxj⟩ := hx
      let y : Fin (n + 3) → H := fun i ↦ GH.koszulTwist (((n + 3 : ℕ) : ℤ) - 1 - i) (x i)
      have hyj : y j = eH := by
        simp only [y, hxj, GH.koszulTwist_apply_of_mem_zero (𝒜.unit_mem_piece_zero c hproj hA hi)]
      rw [show (𝒜.transfer c hh hincl hproj).m (n + 3) x = (𝒜.transfer c hh hincl hproj).taylor
            (of R H ⟨n + 3, by omega⟩ (PiTensorProduct.tprod R y)) by
          rw [taylor_of_tprod, transfer_grading]; congr 1; funext i
          simp only [y, GH.koszulTwist_koszulTwist],
        transfer_taylor, LinearMap.comp_apply, letter_transferBarDifferential,
        letter_of_of_ne_one R H (by intro h; have := congrArg Subtype.val h; simp at this),
        map_zero, zero_add, map_of_tprod]
      exact 𝒜.proj_letter_eq_zero_of_mem_transferUnitQ c
        (𝒜.perturbationSeries_map_incl_mem_transferUnitQ c hh hincl hproj hA hi y j hyj)

include hh hincl hproj in
/-- The extending `A∞` morphism `transferInclusion` of a unital contraction is strictly unital. -/
theorem isStrictlyUnital_transferInclusion (hA : 𝒜.StrictUnit eA) (hi : c.incl eH = eA) :
    (𝒜.transferInclusion c hh hincl hproj).IsStrictlyUnital
      (𝒜.strictUnit_transfer c hh hincl hproj hA hi) hA where
  map_unit := by rw [linearPart_transferInclusion, hi]
  component_eq_zero {n} hn x hx := by
    rcases n with _ | _ | _ | n
    · simp
    · exact absurd rfl hn
    · obtain ⟨i, hxi⟩ := hx
      rw [show x = ![x 0, x 1] from funext fun j ↦ by fin_cases j <;> rfl,
        component_two_transferInclusion]
      fin_cases i <;> [rw [show x 0 = eH from hxi, hi, hA.binary_left];
        rw [show x 1 = eH from hxi, hi, hA.binary_right]] <;> rw [c.homotopy_incl_apply, neg_zero]
    · obtain ⟨j, hxj⟩ := hx
      let y : Fin (n + 3) → H := fun i ↦ GH.koszulTwist (((n + 3 : ℕ) : ℤ) - 1 - i) (x i)
      have hyj : y j = eH := by
        simp only [y, hxj, GH.koszulTwist_apply_of_mem_zero (𝒜.unit_mem_piece_zero c hproj hA hi)]
      rw [AInfinityHom.component_apply _ (n + 3) (by omega), transfer_grading,
        taylor_transferInclusion, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, map_sub, map_of_tprod,
        letter_of_of_ne_one R A (by intro h; have := congrArg Subtype.val h; simp at this),
        zero_sub, neg_eq_zero]
      exact 𝒜.letter_eq_zero_of_mem_transferUnitP c
        (𝒜.homotopy_mem_transferUnitP_of_mem_transferUnitQ c hA hi
          (𝒜.perturbationSeries_map_incl_mem_transferUnitQ c hh hincl hproj hA hi y j hyj))

include hh hincl hproj in
/-- The projection `A∞` morphism `transferProjection` of a unital contraction is strictly unital. -/
theorem isStrictlyUnital_transferProjection (hA : 𝒜.StrictUnit eA) (hi : c.incl eH = eA) :
    (𝒜.transferProjection c hh hincl hproj).IsStrictlyUnital hA
      (𝒜.strictUnit_transfer c hh hincl hproj hA hi) where
  map_unit := by rw [linearPart_transferProjection, 𝒜.proj_unit_eq c hi]
  component_eq_zero {n} hn x hx := by
    rcases n with _ | _ | n
    · simp
    · exact absurd rfl hn
    · obtain ⟨j, hxj⟩ := hx
      let y : Fin (n + 2) → A := fun i ↦ 𝒜.grading.koszulTwist (((n + 2 : ℕ) : ℤ) - 1 - i) (x i)
      have hyj : y j = eA := by
        simp only [y, hxj, 𝒜.grading.koszulTwist_apply_of_mem_zero hA.degree_zero]
      rw [AInfinityHom.component_apply _ (n + 2) (by omega), taylor_transferProjection,
        LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        map_sub, map_of_tprod,
        letter_of_of_ne_one R H (by intro h; have := congrArg Subtype.val h; simp at this),
        zero_sub, neg_eq_zero]
      have hp := LinearMap.congr_fun (letter_comp_map (R := R) c.proj)
        ((𝒜.barTensorTrick c hh hincl hproj).perturbationSeries 𝒜.higherBarDifferential
          (c.reducedTensorWordsHomotopy (𝒜.grading.shift 1)
            (of R A ⟨n + 2, by omega⟩ (PiTensorProduct.tprod R y))))
      simp only [LinearMap.comp_apply] at hp; rw [hp]
      exact 𝒜.proj_letter_eq_zero_of_mem_transferUnitQ c
        (𝒜.perturbationSeries_mem_transferUnitQ c hh hincl hproj hA hi
          (𝒜.higherBarDifferential_mem_transferUnitQ_of_mem_transferUnitP c hh hincl hA
            (𝒜.homotopy_mem_transferUnitP_of_mem_transferUnitQ c hA hi (Submodule.subset_span
              (Or.inr ⟨⟨n + 2, by omega⟩, y, by dsimp; omega, Or.inr (Or.inr ⟨j, hyj⟩), rfl⟩)))))

end UnitalTransfer

end AInfinityAlgebra

/-! ### Strict unitality of inverses of strictly unital `A∞` isomorphisms -/

namespace AInfinityHom

section InverseUnital

open ReducedTensorWords

variable {R : Type uR} {A : Type uA} {B : Type uB} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B}
  {eA : A} {eB : B} {hA : AA.StrictUnit eA} {hB : BB.StrictUnit eB}

private theorem coalgHom_subword_mem_degenerateWords_of_lt {g : ReducedTensorWords R B →ₗ[R] A}
    (hg1 : g (ofLetter R B eB) = eA) {N : ℕ}
    (hgn : ∀ (m : {m : ℕ // 0 < m}), m.val < N → m.val ≠ 1 → ∀ y : Fin m.val → B,
      (∃ i, y i = eB) → g (of R B m (PiTensorProduct.tprod R y)) = 0)
    {n : ℕ} (x : Fin n → B) {a b : ℕ} (hbN : b < N) (hab : a + b ≤ n)
    (hx : ∃ i : Fin n, a ≤ i.val ∧ i.val < a + b ∧ x i = eB) :
    coalgHom R g (subword R x a b) ∈ degenerateWords R A eA := by
  suffices ∀ b (a n : ℕ) (x : Fin n → B), b < N → a + b ≤ n →
      (∃ i : Fin n, a ≤ i.val ∧ i.val < a + b ∧ x i = eB) →
      coalgHom R g (subword R x a b) ∈ degenerateWords R A eA from this b a n x hbN hab hx
  intro b; induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a n x hbN hab ⟨i, hai, hib, hi⟩
    have hvan (c) (hc : 1 < c) (hcN : c < N) (hac : a + c ≤ n) (hic : i.val < a + c) :
        g (subword R x a c) = 0 := by
      rw [subword_eq_of_tprod R x (by omega) hac]
      exact hgn ⟨c, by omega⟩ hcN (by dsimp; omega) _ ⟨⟨i.val - a, by dsimp; omega⟩, by
        convert hi using 1; congr 1; exact Fin.ext (by dsimp; omega)⟩
    rw [coalgHom_subword]; refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun d hd ↦ ?_)
    · by_cases hb1 : b = 1
      · rw [hb1, subword_one R B x (by omega), show x ⟨a, by omega⟩ = eB by
          convert hi using 1; congr 1; exact Fin.ext (by dsimp; omega), hg1]
        exact ofLetter_mem_degenerateWords eA
      · rw [hvan b (by omega) hbN hab hib, map_zero]; exact Submodule.zero_mem _
    · have hdlt : d < b := Finset.mem_range.mp hd
      by_cases hid : i.val < a + d
      · by_cases hd1 : d = 1
        · rw [hd1, subword_one R B x (by omega), show x ⟨a, by omega⟩ = eB by
            convert hi using 1; congr 1; exact Fin.ext (by dsimp; omega), hg1]
          exact prepend_distinguished_mem_degenerateWords _ _
        · rw [hvan d (by omega) (by omega) (by omega) hid, LinearMap.map_zero]
          exact Submodule.zero_mem _
      · by_cases hd0 : d = 0
        · simp [hd0]
        · exact prepend_mem_degenerateWords _ (ih (b - d) (by omega) (a + d) n x (by omega)
            (by omega) ⟨i, by omega, by omega, hi⟩)

/-- The inverse of a strictly unital `A∞` isomorphism is strictly unital. -/
theorem IsStrictlyUnital.inverse {f : AInfinityHom AA BB} (hf : f.IsStrictlyUnital hA hB)
    (hb : Function.Bijective f.linearPart) : (f.inverse hb).IsStrictlyUnital hB hA := by
  set g := f.inverse hb
  have hg1 : g.linearPart eB = eA := hb.1 <| by
    rw [← LinearMap.comp_apply, ← linearPart_comp, f.comp_inverse_cancel hb, linearPart_id,
      LinearMap.id_apply, hf.map_unit]
  have htaylor : ∀ (n : ℕ) (hn : 0 < n), n ≠ 1 → ∀ x : Fin n → B, (∃ i, x i = eB) →
      g.taylor (of R B ⟨n, hn⟩ (PiTensorProduct.tprod R x)) = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hn1 x ⟨i, hi⟩
      have hfg := LinearMap.congr_fun (congrArg taylor (f.comp_inverse_cancel hb))
        (of R B ⟨n, hn⟩ (PiTensorProduct.tprod R x))
      rw [taylor_comp, LinearMap.comp_apply, taylor_id,
        letter_of_of_ne_one R B (fun h' ↦ hn1 (congrArg Subtype.val h')), g.barMap_eq_coalgHom,
        of_tprod_eq_subword R hn x, coalgHom_subword, map_add, ← linearPart_apply, map_sum] at hfg
      simp only [Nat.zero_add] at hfg
      have hsum : ∑ d ∈ Finset.range n, f.taylor (prepend R A (g.taylor (subword R x 0 d))
            (coalgHom R g.taylor (subword R x d (n - d)))) = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by
          have hdlt : d < n := Finset.mem_range.mp hd
          by_cases hd0 : d = 0
          · simp [hd0]
          have hdeg : prepend R A (g.taylor (subword R x 0 d))
              (coalgHom R g.taylor (subword R x d (n - d))) ∈ degenerateWords R A eA := by
            by_cases hid : i.val < d
            · by_cases hd1 : d = 1
              · rw [hd1, subword_one R B x (by omega), show x ⟨0, by omega⟩ = eB by
                    convert hi using 1; congr 1; exact Fin.ext (by dsimp; omega),
                  ← linearPart_apply, hg1]
                exact prepend_distinguished_mem_degenerateWords _ _
              · rw [subword_eq_of_tprod R x (by omega) (by omega), ih d hdlt (by omega) hd1 _
                    ⟨⟨i.val, hid⟩, by convert hi using 1; congr 1; exact Fin.ext (by simp)⟩,
                  LinearMap.map_zero]; exact Submodule.zero_mem _
            · exact prepend_mem_degenerateWords _ (coalgHom_subword_mem_degenerateWords_of_lt
                (by rwa [← linearPart_apply]) (fun m hm hm1 y hy ↦ ih m.val hm m.property hm1 y hy)
                x (by omega) (by omega) ⟨i, by omega, by omega, hi⟩)
          rw [hf.taylor_eq_linearPart_letter hdeg, letter_prepend, map_zero]
      rw [hsum, add_zero, ← of_tprod_eq_subword R hn x] at hfg
      exact hb.1 (hfg.trans (map_zero f.linearPart).symm)
  refine ⟨hg1, fun {n} hn x ⟨i, hi⟩ ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hnpos
  · simp
  · rw [component_apply g n hnpos]
    exact htaylor n hnpos hn _
      ⟨i, by rw [hi, BB.grading.koszulTwist_apply_of_mem_zero hB.degree_zero]⟩

end InverseUnital

end AInfinityHom

/-! ### Section 2: Unital cohomology contraction and unital minimal model over a field -/

namespace AInfinityAlgebra

section CohomologyUnitNontrivial

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]

/-- The cohomology class of a strict unit is nonzero if and only if the cohomology is nontrivial. -/
theorem cohomologyClass_strictUnit_ne_zero_iff_nontrivial {𝒜 : AInfinityAlgebra R A} {eA : A}
    (hA : 𝒜.StrictUnit eA) :
    𝒜.cohomologyClass hA.cohomologicalUnit.cycle ≠ 0 ↔ Nontrivial 𝒜.Cohomology := by
  refine ⟨fun hne ↦ ⟨⟨_, 0, hne⟩⟩, fun _ heq ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_ne (0 : 𝒜.Cohomology)
  exact hc <| by
    rw [← hA.cohomologicalUnit.cohomologyMul_cohomologyClass_left c, heq, map_zero,
      LinearMap.zero_apply]

end CohomologyUnitNontrivial

section UnitalMinimalModel

variable {K : Type uK} {A : Type uA} [Field K] [AddCommGroup A] [Module K A]
  (𝒜 : AInfinityAlgebra K A) {eA : A} (hA : 𝒜.StrictUnit eA)
  (hne : 𝒜.cohomologyClass hA.cohomologicalUnit.cycle ≠ 0)

include hne in
private theorem ker_toSpanSingleton_unit_eq_bot :
    LinearMap.ker (LinearMap.toSpanSingleton K (𝒜.cohomologyGrading.piece 0)
      ⟨𝒜.cohomologyClass hA.cohomologicalUnit.cycle,
        𝒜.cohomologyClass_mem_cohomologyGrading_piece hA.cohomologicalUnit.cycle
          hA.degree_zero⟩) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro c hc; rw [LinearMap.toSpanSingleton_apply] at hc
  rcases smul_eq_zero.mp hc with rfl | hu0 <;> [rfl; exact absurd (congrArg Subtype.val hu0) hne]

private noncomputable def unitFunctionalZero : 𝒜.cohomologyGrading.piece 0 →ₗ[K] K :=
  Classical.choose
    (LinearMap.exists_leftInverse_of_injective _ (𝒜.ker_toSpanSingleton_unit_eq_bot hA hne))

private noncomputable def unitFunctional : 𝒜.Cohomology →ₗ[K] K :=
  𝒜.unitFunctionalZero hA hne ∘ₗ DirectSum.component K ℤ (fun p ↦ 𝒜.cohomologyGrading.piece p) 0 ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜.cohomologyGrading.piece).toLinearMap

private theorem unitFunctional_unit :
    𝒜.unitFunctional hA hne (𝒜.cohomologyClass hA.cohomologicalUnit.cycle) = 1 := by
  have hu := 𝒜.cohomologyClass_mem_cohomologyGrading_piece hA.cohomologicalUnit.cycle hA.degree_zero
  change 𝒜.unitFunctionalZero hA hne (DirectSum.decompose 𝒜.cohomologyGrading.piece _ 0) = 1
  rw [show DirectSum.decompose 𝒜.cohomologyGrading.piece _ 0 = ⟨_, hu⟩ from
    Subtype.ext (DirectSum.decompose_of_mem_same 𝒜.cohomologyGrading.piece hu)]
  simpa only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, LinearMap.id_apply,
    unitFunctionalZero] using LinearMap.congr_fun
      (Classical.choose_spec (LinearMap.exists_leftInverse_of_injective _
        (𝒜.ker_toSpanSingleton_unit_eq_bot hA hne))) (1 : K)

private noncomputable def unitalIncl : 𝒜.Cohomology →ₗ[K] A :=
  𝒜.cohomologyContraction.incl + (𝒜.unitFunctional hA hne).smulRight
    (eA - 𝒜.cohomologyContraction.incl (𝒜.cohomologyClass hA.cohomologicalUnit.cycle))

private theorem unitalIncl_mem_cycles (x : 𝒜.Cohomology) : 𝒜.unitalIncl hA hne x ∈ 𝒜.cycles :=
  𝒜.cycles.add_mem (𝒜.cohomologyContraction_incl_mem_cycles x)
    (𝒜.cycles.smul_mem _ (𝒜.cycles.sub_mem hA.cohomologicalUnit.cycle
      (𝒜.cohomologyContraction_incl_mem_cycles _)))

private theorem proj_comp_unitalIncl :
    𝒜.cohomologyContraction.proj ∘ₗ 𝒜.unitalIncl hA hne = LinearMap.id :=
  LinearMap.ext fun x ↦ by
    change 𝒜.cohomologyContraction.proj (𝒜.cohomologyContraction.incl x +
      𝒜.unitFunctional hA hne x •
        (eA - 𝒜.cohomologyContraction.incl (𝒜.cohomologyClass hA.cohomologicalUnit.cycle))) = x
    rw [map_add, 𝒜.cohomologyContraction.proj_incl_apply, map_smul, map_sub,
      𝒜.cohomologyContraction_proj_of_mem_cycles hA.cohomologicalUnit.cycle,
      𝒜.cohomologyContraction.proj_incl_apply, sub_self, smul_zero, add_zero]

/-- Homogeneous special contraction onto cohomology sending `[eA]` to `eA` over a field. -/
noncomputable def unitalCohomologyContraction :
    LinearSpecialContraction 𝒜.differential (0 : Module.End K 𝒜.Cohomology) where
  incl := 𝒜.unitalIncl hA hne
  proj := 𝒜.cohomologyContraction.proj
  homotopy := 𝒜.cohomologyContraction.homotopy ∘ₗ
    (LinearMap.id - 𝒜.unitalIncl hA hne ∘ₗ 𝒜.cohomologyContraction.proj)
  dM_comp_incl := LinearMap.ext fun x ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero, differential_apply,
      ← mem_cycles] using 𝒜.unitalIncl_mem_cycles hA hne x
  proj_comp_dM := 𝒜.cohomologyContraction.proj_comp_dM
  proj_comp_incl := 𝒜.proj_comp_unitalIncl hA hne
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun x ↦ by
    have hd (y) : 𝒜.differential (𝒜.unitalIncl hA hne y) = 0 := by
      simpa only [differential_apply, ← mem_cycles] using 𝒜.unitalIncl_mem_cycles hA hne y
    have hp (y) : 𝒜.cohomologyContraction.proj (𝒜.unitalIncl hA hne y) = y :=
      LinearMap.congr_fun (𝒜.proj_comp_unitalIncl hA hne) y
    have hc := LinearMap.congr_fun 𝒜.cohomologyContraction.dM_comp_homotopy_add_homotopy_comp_dM
      (x - 𝒜.unitalIncl hA hne (𝒜.cohomologyContraction.proj x))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_sub, hp, map_zero, hd, 𝒜.cohomologyContraction.proj_dM_apply]
      at hc ⊢
    abel_nf at hc ⊢; exact hc
  homotopy_comp_incl := by
    rw [LinearMap.comp_assoc, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc,
      𝒜.proj_comp_unitalIncl hA hne, LinearMap.comp_id, sub_self, LinearMap.comp_zero]
  proj_comp_homotopy := by
    rw [← LinearMap.comp_assoc, 𝒜.cohomologyContraction.proj_comp_homotopy, LinearMap.zero_comp]
  homotopy_comp_homotopy := LinearMap.ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      𝒜.cohomologyContraction.homotopy_homotopy_apply,
      𝒜.cohomologyContraction.proj_homotopy_apply, map_zero, sub_zero, LinearMap.zero_apply]

/-- The inclusion of the unital cohomology contraction sends `[eA]` to `eA`. -/
@[simp] theorem unitalCohomologyContraction_incl_unit :
    (𝒜.unitalCohomologyContraction hA hne).incl (𝒜.cohomologyClass hA.cohomologicalUnit.cycle) =
      eA := by
  change 𝒜.cohomologyContraction.incl _ + 𝒜.unitFunctional hA hne _ • (eA - _) = eA
  rw [𝒜.unitFunctional_unit hA hne, one_smul, add_sub_cancel]

/-- The projection of `unitalCohomologyContraction` equals `cohomologyContraction.proj`. -/
@[simp] theorem unitalCohomologyContraction_proj :
    (𝒜.unitalCohomologyContraction hA hne).proj = 𝒜.cohomologyContraction.proj := (rfl)

/-- The inclusion of the unital cohomology contraction maps into cycles. -/
theorem unitalCohomologyContraction_incl_mem_cycles (x : 𝒜.Cohomology) :
    (𝒜.unitalCohomologyContraction hA hne).incl x ∈ 𝒜.cycles := 𝒜.unitalIncl_mem_cycles hA hne x

/-- The projection of the unital cohomology contraction sends every cycle to its class. -/
theorem unitalCohomologyContraction_proj_of_mem_cycles {x : A} (hx : x ∈ 𝒜.cycles) :
    (𝒜.unitalCohomologyContraction hA hne).proj x = 𝒜.cohomologyClass hx :=
  𝒜.cohomologyContraction_proj_of_mem_cycles hx

/-- The inclusion of the unital cohomology contraction picks a representative of each class. -/
@[simp] theorem cohomologyClass_unitalCohomologyContraction_incl (x : 𝒜.Cohomology) :
    𝒜.cohomologyClass (𝒜.unitalCohomologyContraction_incl_mem_cycles hA hne x) = x := by
  rw [← 𝒜.unitalCohomologyContraction_proj_of_mem_cycles hA hne,
    (𝒜.unitalCohomologyContraction hA hne).proj_incl_apply]

/-- The inclusion of the unital cohomology contraction has degree `0`. -/
theorem isHomogeneous_unitalCohomologyContraction_incl :
    LinearMap.IsHomogeneous (𝒜.unitalCohomologyContraction hA hne).incl
      𝒜.cohomologyGrading.piece 𝒜.grading.piece 0 := by
  rw [LinearMap.isHomogeneous_def]; intro p x hx; rw [add_zero]
  change 𝒜.cohomologyContraction.incl x + 𝒜.unitFunctional hA hne x •
    (eA - 𝒜.cohomologyContraction.incl (𝒜.cohomologyClass hA.cohomologicalUnit.cycle)) ∈
    𝒜.grading.piece p
  by_cases hp : p = 0
  · subst hp; refine Submodule.add_mem _
      (by simpa using 𝒜.isHomogeneous_cohomologyContraction_incl.map_mem hx)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ hA.degree_zero ?_))
    simpa using 𝒜.isHomogeneous_cohomologyContraction_incl.map_mem
      (𝒜.cohomologyClass_mem_cohomologyGrading_piece hA.cohomologicalUnit.cycle hA.degree_zero)
  · have hf0 : 𝒜.unitFunctional hA hne x = 0 := by
      change 𝒜.unitFunctionalZero hA hne (DirectSum.decompose 𝒜.cohomologyGrading.piece x 0) = 0
      rw [show DirectSum.decompose 𝒜.cohomologyGrading.piece x 0 = 0 from
        Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜.cohomologyGrading.piece hx hp), map_zero]
    rw [hf0, zero_smul, add_zero]
    simpa using 𝒜.isHomogeneous_cohomologyContraction_incl.map_mem hx

/-- The projection of the unital cohomology contraction has degree `0`. -/
theorem isHomogeneous_unitalCohomologyContraction_proj :
    LinearMap.IsHomogeneous (𝒜.unitalCohomologyContraction hA hne).proj
      𝒜.grading.piece 𝒜.cohomologyGrading.piece 0 := 𝒜.isHomogeneous_cohomologyContraction_proj

/-- The homotopy of the unital cohomology contraction has degree `-1`. -/
theorem isHomogeneous_unitalCohomologyContraction_homotopy :
    LinearMap.IsHomogeneous (𝒜.unitalCohomologyContraction hA hne).homotopy
      𝒜.grading.piece 𝒜.grading.piece (-1) := by
  have hip : LinearMap.IsHomogeneous (LinearMap.id - (𝒜.unitalCohomologyContraction hA hne).incl ∘ₗ
        (𝒜.unitalCohomologyContraction hA hne).proj) 𝒜.grading.piece 𝒜.grading.piece 0 :=
    LinearMap.IsHomogeneous.sub (LinearMap.isHomogeneous_id _) (by
      simpa only [add_zero] using (𝒜.isHomogeneous_unitalCohomologyContraction_incl hA hne).comp
        (𝒜.isHomogeneous_unitalCohomologyContraction_proj hA hne))
  change LinearMap.IsHomogeneous (𝒜.cohomologyContraction.homotopy ∘ₗ (LinearMap.id -
    (𝒜.unitalCohomologyContraction hA hne).incl ∘ₗ (𝒜.unitalCohomologyContraction hA hne).proj))
    𝒜.grading.piece 𝒜.grading.piece (-1)
  simpa only [zero_add] using 𝒜.isHomogeneous_cohomologyContraction_homotopy.comp hip

/-- Strictly unital minimal `A∞` model on cohomology over a field when `[eA] ≠ 0`. -/
noncomputable def unitalMinimalModel : AInfinityAlgebra K 𝒜.Cohomology :=
  𝒜.transfer (𝒜.unitalCohomologyContraction hA hne)
    (𝒜.isHomogeneous_unitalCohomologyContraction_homotopy hA hne)
    (𝒜.isHomogeneous_unitalCohomologyContraction_incl hA hne)
    (𝒜.isHomogeneous_unitalCohomologyContraction_proj hA hne)

@[simp] theorem unitalMinimalModel_grading :
    (𝒜.unitalMinimalModel hA hne).grading = 𝒜.cohomologyGrading := 𝒜.transfer_grading ..

/-- The unital minimal model is minimal. -/
theorem isMinimal_unitalMinimalModel : (𝒜.unitalMinimalModel hA hne).IsMinimal :=
  𝒜.isMinimal_transfer _ _ _ _ rfl

@[simp] theorem unitalMinimalModel_differential :
    (𝒜.unitalMinimalModel hA hne).differential = 0 :=
  (𝒜.unitalMinimalModel hA hne).isMinimal_def.mp (𝒜.isMinimal_unitalMinimalModel hA hne)

/-- The binary operation of the unital minimal model is the cohomology product. -/
@[simp] theorem unitalMinimalModel_m_two (x y : 𝒜.Cohomology) :
    (𝒜.unitalMinimalModel hA hne).m 2 ![x, y] = x * y := by
  have hz : 𝒜.mul ((𝒜.unitalCohomologyContraction hA hne).incl x)
      ((𝒜.unitalCohomologyContraction hA hne).incl y) ∈ 𝒜.cycles := by
    simpa only [mul_apply] using 𝒜.m_two_mem_cycles
      (𝒜.unitalCohomologyContraction_incl_mem_cycles hA hne x)
      (𝒜.unitalCohomologyContraction_incl_mem_cycles hA hne y)
  rw [unitalMinimalModel, mul_transfer, unitalCohomologyContraction_proj_of_mem_cycles _ _ _ hz]
  simpa only [mul_apply, cohomologyClass_unitalCohomologyContraction_incl,
    𝒜.cohomology_mul_eq_cohomologyMul] using (𝒜.cohomologyMul_cohomologyClass
      (𝒜.unitalCohomologyContraction_incl_mem_cycles hA hne x)
      (𝒜.unitalCohomologyContraction_incl_mem_cycles hA hne y)).symm

/-- The cohomology class of the strict unit is a strict unit of `unitalMinimalModel`. -/
theorem strictUnit_unitalMinimalModel :
    (𝒜.unitalMinimalModel hA hne).StrictUnit (𝒜.cohomologyClass hA.cohomologicalUnit.cycle) :=
  𝒜.strictUnit_transfer _ _ _ _ hA (𝒜.unitalCohomologyContraction_incl_unit hA hne)

/-- Extending strictly unital `A∞` quasi-isomorphism from `unitalMinimalModel` to `𝒜`. -/
noncomputable def unitalMinimalModelInclusion : AInfinityHom (𝒜.unitalMinimalModel hA hne) 𝒜 :=
  𝒜.transferInclusion (𝒜.unitalCohomologyContraction hA hne)
    (𝒜.isHomogeneous_unitalCohomologyContraction_homotopy hA hne)
    (𝒜.isHomogeneous_unitalCohomologyContraction_incl hA hne)
    (𝒜.isHomogeneous_unitalCohomologyContraction_proj hA hne)

@[simp] theorem linearPart_unitalMinimalModelInclusion :
    (𝒜.unitalMinimalModelInclusion hA hne).linearPart =
      (𝒜.unitalCohomologyContraction hA hne).incl := 𝒜.linearPart_transferInclusion ..

/-- `unitalMinimalModelInclusion` is strictly unital. -/
theorem isStrictlyUnital_unitalMinimalModelInclusion :
    (𝒜.unitalMinimalModelInclusion hA hne).IsStrictlyUnital
      (𝒜.strictUnit_unitalMinimalModel hA hne) hA :=
  𝒜.isStrictlyUnital_transferInclusion _ _ _ _ hA (𝒜.unitalCohomologyContraction_incl_unit hA hne)

/-- `unitalMinimalModelInclusion` is a quasi-isomorphism. -/
theorem isQuasiIso_unitalMinimalModelInclusion :
    (𝒜.unitalMinimalModelInclusion hA hne).IsQuasiIso := 𝒜.isQuasiIso_transferInclusion ..

/-- Strictly unital `A∞` quasi-isomorphism from `𝒜` to `unitalMinimalModel`. -/
noncomputable def unitalMinimalModelProjection : AInfinityHom 𝒜 (𝒜.unitalMinimalModel hA hne) :=
  𝒜.transferProjection (𝒜.unitalCohomologyContraction hA hne)
    (𝒜.isHomogeneous_unitalCohomologyContraction_homotopy hA hne)
    (𝒜.isHomogeneous_unitalCohomologyContraction_incl hA hne)
    (𝒜.isHomogeneous_unitalCohomologyContraction_proj hA hne)

@[simp] theorem linearPart_unitalMinimalModelProjection :
    (𝒜.unitalMinimalModelProjection hA hne).linearPart =
      (𝒜.unitalCohomologyContraction hA hne).proj := 𝒜.linearPart_transferProjection ..

/-- `unitalMinimalModelProjection` is strictly unital. -/
theorem isStrictlyUnital_unitalMinimalModelProjection :
    (𝒜.unitalMinimalModelProjection hA hne).IsStrictlyUnital
      hA (𝒜.strictUnit_unitalMinimalModel hA hne) :=
  𝒜.isStrictlyUnital_transferProjection _ _ _ _ hA (𝒜.unitalCohomologyContraction_incl_unit hA hne)

/-- `unitalMinimalModelProjection` is a quasi-isomorphism. -/
theorem isQuasiIso_unitalMinimalModelProjection :
    (𝒜.unitalMinimalModelProjection hA hne).IsQuasiIso := 𝒜.isQuasiIso_transferProjection ..

/-- `unitalMinimalModelProjection` is a left inverse to `unitalMinimalModelInclusion`. -/
@[simp] theorem unitalMinimalModelProjection_comp_unitalMinimalModelInclusion :
    (𝒜.unitalMinimalModelProjection hA hne).comp (𝒜.unitalMinimalModelInclusion hA hne) =
      AInfinityHom.id (𝒜.unitalMinimalModel hA hne) :=
  𝒜.transferProjection_comp_transferInclusion ..

/-- `unitalMinimalModelProjection` induces the canonical identification on cohomology. -/
@[simp] theorem cohomologyMap_unitalMinimalModelProjection (x : 𝒜.Cohomology) :
    (𝒜.unitalMinimalModelProjection hA hne).cohomologyMap x =
      (𝒜.isMinimal_unitalMinimalModel hA hne).cohomologyEquiv x := by
  obtain ⟨z, hz, rfl⟩ := 𝒜.exists_cohomologyClass_eq x
  rw [AInfinityHom.cohomologyMap_cohomologyClass, IsMinimal.cohomologyEquiv_apply]; congr 1
  rw [linearPart_unitalMinimalModelProjection, unitalCohomologyContraction_proj_of_mem_cycles]

/-- `unitalMinimalModelInclusion` induces the inverse canonical identification on cohomology. -/
theorem cohomologyMap_unitalMinimalModelInclusion_cohomologyEquiv (x : 𝒜.Cohomology) :
    (𝒜.unitalMinimalModelInclusion hA hne).cohomologyMap
        ((𝒜.isMinimal_unitalMinimalModel hA hne).cohomologyEquiv x) = x := by
  rw [IsMinimal.cohomologyEquiv_apply, AInfinityHom.cohomologyMap_cohomologyClass]; simp

end UnitalMinimalModel

/-! ### Section 3: Unitally positive subalgebra and functorial restriction -/

section UnitallyPositive

variable {R : Type uR} {A : Type uA} [CommRing R] [AddCommGroup A] [Module R A]
  (𝒜 : AInfinityAlgebra R A) {e : A}

/-- The unitally positive submodule `R · e ⊕ ⨁_{p > 0} A^p` of a graded `A∞` algebra. -/
def unitallyPositiveSubmodule (e : A) : Submodule R A :=
  Submodule.span R {e} ⊔ ⨆ (p : {p : ℤ // 0 < p}), 𝒜.grading.piece p.val

/-- The distinguished element belongs to `unitallyPositiveSubmodule`. -/
theorem mem_unitallyPositiveSubmodule_self (e : A) : e ∈ 𝒜.unitallyPositiveSubmodule e :=
  Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton e))

/-- Every strictly positive homogeneous piece lies in `unitallyPositiveSubmodule`. -/
theorem piece_le_unitallyPositiveSubmodule (e : A) {p : ℤ} (hp : 0 < p) :
    𝒜.grading.piece p ≤ 𝒜.unitallyPositiveSubmodule e :=
  le_sup_of_le_right (le_iSup (fun q : {q : ℤ // 0 < q} ↦ 𝒜.grading.piece q.val) ⟨p, hp⟩)

/-- For `e ∈ A^0`, the unitally positive submodule is homogeneous. -/
theorem isHomogeneous_unitallyPositiveSubmodule (he : e ∈ 𝒜.grading.piece 0) :
    DirectSum.SetLike.IsHomogeneous 𝒜.grading.piece (𝒜.unitallyPositiveSubmodule e) := by
  have hspan : DirectSum.SetLike.IsHomogeneous 𝒜.grading.piece (Submodule.span R {e}) :=
    𝒜.grading.isHomogeneous_span {e} fun x hx ↦ ⟨0, by rw [Set.mem_singleton_iff.mp hx]; exact he⟩
  have hpos : DirectSum.SetLike.IsHomogeneous 𝒜.grading.piece
      (⨆ (p : {p : ℤ // 0 < p}), 𝒜.grading.piece p.val) := fun q x hx ↦ by
    induction hx using Submodule.iSup_induction' with
    | mem p y hy =>
      by_cases hpq : p.val = q
      · subst hpq; rw [DirectSum.decompose_of_mem_same 𝒜.grading.piece hy]
        exact le_iSup (fun p : {p : ℤ // 0 < p} ↦ 𝒜.grading.piece p.val) p hy
      · rw [DirectSum.decompose_of_mem_ne 𝒜.grading.piece hy hpq]; exact Submodule.zero_mem _
    | zero => simp
    | add _ _ _ _ hu hv => simpa using Submodule.add_mem _ hu hv
  intro q x hx; obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  simpa only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add] using
    Submodule.add_mem (𝒜.unitallyPositiveSubmodule e) (Submodule.mem_sup_left (hspan q hu))
      (Submodule.mem_sup_right (hpos q hv))

/-- The inherited internal `ℤ`-grading on `unitallyPositiveSubmodule`. -/
noncomputable def unitallyPositiveGrading (hA : 𝒜.StrictUnit e) :
    InternalGrading R (𝒜.unitallyPositiveSubmodule e) ℤ :=
  𝒜.grading.submodule _ (𝒜.isHomogeneous_unitallyPositiveSubmodule hA.degree_zero)

@[simp] theorem mem_unitallyPositiveGrading_piece (hA : 𝒜.StrictUnit e) {p : ℤ}
    {x : 𝒜.unitallyPositiveSubmodule e} :
    x ∈ (𝒜.unitallyPositiveGrading hA).piece p ↔ (x : A) ∈ 𝒜.grading.piece p :=
  InternalGrading.mem_submodule_piece ..

private theorem decompose_pos_eq_zero {q : ℤ} (hq : q ≤ 0) {v : A}
    (hv : v ∈ ⨆ (p : {p : ℤ // 0 < p}), 𝒜.grading.piece p.val) :
    (DirectSum.decompose 𝒜.grading.piece v q : A) = 0 := by
  induction hv using Submodule.iSup_induction' with
  | mem p y hy =>
    exact DirectSum.decompose_of_mem_ne 𝒜.grading.piece hy (by have := p.property; omega)
  | zero => simp
  | add _ _ _ _ ha hb => simpa using congrArg₂ (· + ·) ha hb

/-- An element of `unitallyPositiveSubmodule` of degree `0` is a scalar multiple of `e`. -/
theorem mem_span_unit_of_mem_unitallyPositiveSubmodule_zero (hA : 𝒜.StrictUnit e) {x : A}
    (hx : x ∈ 𝒜.unitallyPositiveSubmodule e) (hx0 : x ∈ 𝒜.grading.piece 0) :
    x ∈ Submodule.span R {e} := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hv0 : v ∈ 𝒜.grading.piece 0 := by
    simpa only [add_sub_cancel_left] using
      Submodule.sub_mem _ hx0 (Submodule.smul_mem _ r hA.degree_zero)
  have h := 𝒜.decompose_pos_eq_zero (le_refl 0) hv
  rw [DirectSum.decompose_of_mem_same 𝒜.grading.piece hv0] at h
  rw [h, add_zero]; exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton e))

/-- `unitallyPositiveSubmodule` has no nonzero elements in strictly negative degrees. -/
theorem eq_zero_of_mem_unitallyPositiveSubmodule_of_neg (hA : 𝒜.StrictUnit e) {p : ℤ} (hp : p < 0)
    {x : A} (hx : x ∈ 𝒜.unitallyPositiveSubmodule e) (hxp : x ∈ 𝒜.grading.piece p) : x = 0 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hsum : (DirectSum.decompose 𝒜.grading.piece (r • e + v) p : A) = 0 := by
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      DirectSum.decompose_of_mem_ne 𝒜.grading.piece (Submodule.smul_mem _ r hA.degree_zero)
        (ne_of_gt hp), 𝒜.decompose_pos_eq_zero (le_of_lt hp) hv, add_zero]
  rwa [DirectSum.decompose_of_mem_same 𝒜.grading.piece hxp] at hsum

private theorem multilinear_mem_of_unitallyPositive {B : Type uB} [AddCommGroup B] [Module R B]
    {GB : InternalGrading R B ℤ} {n : ℕ} (M : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) B)
    (hkill : ∀ x : Fin n → A, (∃ i, x i = e) → M x = 0)
    (hpos : ∀ (d : Fin n → ℤ) (x : Fin n → A), (∀ i, 0 < d i) →
      (∀ i, x i ∈ 𝒜.grading.piece (d i)) → M x ∈ ⨆ (q : {q : ℤ // 0 < q}), GB.piece q.val)
    (x : Fin n → A) (hx : ∀ i, x i ∈ 𝒜.unitallyPositiveSubmodule e) :
    M x ∈ ⨆ (q : {q : ℤ // 0 < q}), GB.piece q.val := by
  have hkill_span (y : Fin n → A) : (∃ i, y i ∈ Submodule.span R {e}) → M y = 0 := fun ⟨i, hi⟩ ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hi
    rw [show y = Function.update y i (r • e) by rw [hr, Function.update_eq_self],
      M.map_update_smul, hkill _ ⟨i, by simp⟩, smul_zero]
  have hstep : ∀ (m : ℕ) (y : Fin n → A), m ≤ n →
      (∀ i : Fin n, i.val < n - m → ∃ d > 0, y i ∈ 𝒜.grading.piece d) →
      (∀ i : Fin n, n - m ≤ i.val → y i ∈ 𝒜.unitallyPositiveSubmodule e) →
      M y ∈ ⨆ (q : {q : ℤ // 0 < q}), GB.piece q.val := by
    intro m; induction m with
    | zero =>
      intro y _ hy _; choose d hd hmem using fun i : Fin n ↦ hy i (by have := i.isLt; omega)
      exact hpos d y hd hmem
    | succ m ih =>
      intro y hm hlo hhi; let idx : Fin n := ⟨n - (m + 1), by omega⟩
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hhi idx (by dsimp [idx]; omega))
      rw [show y = Function.update y idx (u + v) by rw [huv, Function.update_eq_self],
        M.map_update_add, hkill_span _ ⟨idx, by simpa⟩, zero_add]
      clear huv u hu; induction hv using Submodule.iSup_induction' with
      | mem p w hw =>
        refine ih (Function.update y idx w) (by omega) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · by_cases hEq : i = idx
          · subst hEq; exact ⟨p.val, p.property, by simpa⟩
          · rw [Function.update_of_ne hEq]
            exact hlo i (by have : i.val ≠ n - (m + 1) := fun h ↦ hEq (Fin.ext h); omega)
        · rw [Function.update_of_ne (fun h ↦ by subst h; dsimp [idx] at hi; omega)]
          exact hhi i (by omega)
      | zero => rw [M.map_update_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [M.map_update_add]; exact Submodule.add_mem _ ha hb
  exact hstep n x le_rfl (fun _ hi ↦ absurd hi (by omega)) (fun i _ ↦ hx i)

/-- Every `A∞` operation `m n` of a strictly unital `A∞` algebra preserves
`unitallyPositiveSubmodule`. -/
theorem m_mem_unitallyPositiveSubmodule (hA : 𝒜.StrictUnit e) (n : ℕ) (x : Fin n → A)
    (hx : ∀ i, x i ∈ 𝒜.unitallyPositiveSubmodule e) :
    𝒜.m n x ∈ 𝒜.unitallyPositiveSubmodule e := by
  rcases n with _ | _ | _ | n
  · simp
  · exact Submodule.mem_sup_right (𝒜.multilinear_mem_of_unitallyPositive (GB := 𝒜.grading) (𝒜.m 1)
      (fun y ⟨i, hi⟩ ↦ by
        rw [show y = ![e] from funext fun j ↦ by fin_cases i; fin_cases j; exact hi,
          ← 𝒜.differential_apply, hA.differential_eq_zero])
      (fun d y hd hy ↦ le_iSup (fun q : {q : ℤ // 0 < q} ↦ 𝒜.grading.piece q.val)
        ⟨∑ i, d i + (2 - 1), by have := hd 0; simp at *; omega⟩
        ((𝒜.m_degree 1 one_pos).map_mem d y hy)) x hx)
  · obtain ⟨u0, hu0, v0, hv0, h0⟩ := Submodule.mem_sup.mp (hx 0)
    obtain ⟨u1, hu1, v1, hv1, h1⟩ := Submodule.mem_sup.mp (hx 1)
    obtain ⟨r0, rfl⟩ := Submodule.mem_span_singleton.mp hu0
    obtain ⟨r1, rfl⟩ := Submodule.mem_span_singleton.mp hu1
    rw [show x = ![x 0, x 1] from funext fun i ↦ by fin_cases i <;> rfl, ← h0, ← h1,
      ← 𝒜.mul_apply, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
    · rw [map_smul, map_smul, LinearMap.smul_apply, 𝒜.mul_apply, hA.binary_left]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (𝒜.mem_unitallyPositiveSubmodule_self e))
    · rw [map_smul, 𝒜.mul_apply, hA.binary_right]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_right hv0)
    · rw [map_smul, LinearMap.smul_apply, 𝒜.mul_apply, hA.binary_left]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_right hv1)
    · clear h0 h1 hx; induction hv0 using Submodule.iSup_induction' with
      | mem p w hw =>
        induction hv1 using Submodule.iSup_induction' with
        | mem q z hz =>
          refine 𝒜.piece_le_unitallyPositiveSubmodule e (p := p.val + q.val)
            (by have := p.property; have := q.property; omega) ?_
          rw [𝒜.mul_apply]; simpa [Fin.sum_univ_two] using
            (𝒜.m_degree 2 two_pos).map_mem ![p.val, q.val] ![w,
              z] fun i ↦ by fin_cases i <;> assumption
        | zero => simp
        | add _ _ _ _ hb1 hb2 => simpa only [map_add] using Submodule.add_mem _ hb1 hb2
      | zero => simp
      | add _ _ _ _ ha1 ha2 =>
        simpa only [map_add, LinearMap.add_apply] using Submodule.add_mem _ ha1 ha2
  · refine Submodule.mem_sup_right (𝒜.multilinear_mem_of_unitallyPositive (GB := 𝒜.grading)
      (𝒜.m (n + 3)) (fun y hy ↦ hA.higher (n + 3) (by omega) y hy) (fun d y hd hy ↦ ?_) x hx)
    have hsum : (n + 3 : ℤ) ≤ ∑ i : Fin (n + 3), d i :=
      (by simp : (n + 3 : ℤ) = ∑ _ : Fin (n + 3), (1 : ℤ)).trans_le
        (Finset.sum_le_sum fun i _ ↦ by linarith [hd i])
    exact le_iSup (fun q : {q : ℤ // 0 < q} ↦ 𝒜.grading.piece q.val) ⟨_, by omega⟩
      ((𝒜.m_degree (n + 3) (by omega)).map_mem d y hy)

private def unitallyPositiveM (hA : 𝒜.StrictUnit e) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ 𝒜.unitallyPositiveSubmodule e)
      (𝒜.unitallyPositiveSubmodule e) :=
  ((𝒜.m n).compLinearMap fun _ ↦ (𝒜.unitallyPositiveSubmodule e).subtype).codRestrict _ fun x ↦
    𝒜.m_mem_unitallyPositiveSubmodule hA n (fun i ↦ (x i : A)) fun i ↦ (x i).property

/-- The unitally positive `A∞` subalgebra `R · e ⊕ ⨁_{p > 0} A^p` of a strictly unital `A∞`
algebra. -/
noncomputable def unitallyPositiveAlgebra (hA : 𝒜.StrictUnit e) :
    AInfinityAlgebra R (𝒜.unitallyPositiveSubmodule e) :=
  AInfinityAlgebra.ofStasheff (𝒜.unitallyPositiveGrading hA) (𝒜.unitallyPositiveM hA)
    (by ext x; simp [unitallyPositiveM])
    (fun n hn ↦ by
      rw [MultilinearMap.isHomogeneous_def]; intro d x hx; rw [𝒜.mem_unitallyPositiveGrading_piece]
      exact (𝒜.m_degree n hn).map_mem d (fun i ↦ (x i : A)) fun i ↦
        (𝒜.mem_unitallyPositiveGrading_piece hA).mp (hx i))
    (AInfinity.suspensionTaylor (𝒜.unitallyPositiveGrading hA) (𝒜.unitallyPositiveM hA))
    (AInfinity.isSuspension_suspensionTaylor _ _)
    (fun n _ d x hx ↦ Subtype.ext <| by
      change (𝒜.unitallyPositiveSubmodule e).subtype
        (AInfinity.stasheffSum (𝒜.unitallyPositiveM hA) d x n) = 0
      rw [AInfinity.map_stasheffSum (m := 𝒜.unitallyPositiveM hA) (d := d) (x := x)
        (𝒜.unitallyPositiveSubmodule e).subtype 𝒜.m (fun _ _ ↦ rfl) n]
      exact 𝒜.stasheff n d (fun i ↦ (x i : A)) fun i hi ↦
        (𝒜.mem_unitallyPositiveGrading_piece hA).mp (hx i hi))

@[simp] theorem unitallyPositiveAlgebra_grading (hA : 𝒜.StrictUnit e) :
    (𝒜.unitallyPositiveAlgebra hA).grading = 𝒜.unitallyPositiveGrading hA := ofStasheff_grading ..

@[simp] theorem coe_unitallyPositiveAlgebra_m (hA : 𝒜.StrictUnit e) (n : ℕ)
    (x : Fin n → 𝒜.unitallyPositiveSubmodule e) :
    (((𝒜.unitallyPositiveAlgebra hA).m n x : 𝒜.unitallyPositiveSubmodule e) : A) =
      𝒜.m n (fun i ↦ (x i : A)) := by rw [unitallyPositiveAlgebra, ofStasheff_m]; rfl

theorem coe_unitallyPositiveAlgebra_differential (hA : 𝒜.StrictUnit e)
    (x : 𝒜.unitallyPositiveSubmodule e) :
    (((𝒜.unitallyPositiveAlgebra hA).differential x : 𝒜.unitallyPositiveSubmodule e) : A) =
      𝒜.differential (x : A) := by
  rw [differential_apply, coe_unitallyPositiveAlgebra_m, differential_apply]
  congr 1; funext i; fin_cases i; rfl

/-- The distinguished strict unit as an element of `unitallyPositiveSubmodule`. -/
def unitallyPositiveUnit (e : A) : 𝒜.unitallyPositiveSubmodule e :=
  ⟨e, 𝒜.mem_unitallyPositiveSubmodule_self e⟩

@[simp] theorem coe_unitallyPositiveUnit (e : A) : ((𝒜.unitallyPositiveUnit e : _) : A) = e := (rfl)

/-- The element `e` is a strict unit of `unitallyPositiveAlgebra`. -/
theorem strictUnit_unitallyPositiveAlgebra (hA : 𝒜.StrictUnit e) :
    (𝒜.unitallyPositiveAlgebra hA).StrictUnit (𝒜.unitallyPositiveUnit e) where
  degree_zero := by
    rw [unitallyPositiveAlgebra_grading, mem_unitallyPositiveGrading_piece]; exact hA.degree_zero
  binary_left x := Subtype.ext <| by
    rw [coe_unitallyPositiveAlgebra_m]
    convert hA.binary_left (x : A) using 2; funext i; fin_cases i <;> rfl
  binary_right x := Subtype.ext <| by
    rw [coe_unitallyPositiveAlgebra_m]
    convert hA.binary_right (x : A) using 2; funext i; fin_cases i <;> rfl
  higher n hn x := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
    rw [coe_unitallyPositiveAlgebra_m, Submodule.coe_zero]
    exact hA.higher n hn (fun j ↦ (x j : A)) ⟨i, congrArg Subtype.val hi⟩

/-- If `𝒜` is minimal, then `unitallyPositiveAlgebra` is minimal. -/
theorem isMinimal_unitallyPositiveAlgebra (hA : 𝒜.StrictUnit e) (hmin : 𝒜.IsMinimal) :
    (𝒜.unitallyPositiveAlgebra hA).IsMinimal :=
  (isMinimal_def _).mpr <| LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [coe_unitallyPositiveAlgebra_differential, 𝒜.isMinimal_def.mp hmin]; rfl

/-- The strict inclusion of `unitallyPositiveAlgebra` into `𝒜`. -/
def unitallyPositiveInclusion (hA : 𝒜.StrictUnit e) :
    AInfinityStrictHom (𝒜.unitallyPositiveAlgebra hA) 𝒜 where
  toLinearMap := (𝒜.unitallyPositiveSubmodule e).subtype
  map_mem' hx := by rwa [unitallyPositiveAlgebra_grading, mem_unitallyPositiveGrading_piece] at hx
  map_m' n := by ext x; exact 𝒜.coe_unitallyPositiveAlgebra_m hA n x

@[simp] theorem coe_unitallyPositiveInclusion (hA : 𝒜.StrictUnit e)
    (x : 𝒜.unitallyPositiveSubmodule e) : 𝒜.unitallyPositiveInclusion hA x = (x : A) := (rfl)

/-- The inclusion of `unitallyPositiveAlgebra` into `𝒜` is strictly unital. -/
theorem isStrictlyUnital_unitallyPositiveInclusion (hA : 𝒜.StrictUnit e) :
    (𝒜.unitallyPositiveInclusion hA).toAInfinityHom.IsStrictlyUnital
      (𝒜.strictUnit_unitallyPositiveAlgebra hA) hA :=
  (AInfinityHom.isStrict_toAInfinityHom _).isStrictlyUnital (by simp)

end UnitallyPositive

end AInfinityAlgebra

namespace AInfinityHom

section RestrictUnitallyPositive

open ReducedTensorWords

variable {R : Type uR} {A : Type uA} {B : Type uB} {C : Type uC} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B} {CC : AInfinityAlgebra R C}
  {eA : A} {eB : B} {eC : C}
  {hA : AA.StrictUnit eA} {hB : BB.StrictUnit eB} {hC : CC.StrictUnit eC}

/-- Every component of a strictly unital `A∞` morphism preserves unitally positive submodules. -/
theorem IsStrictlyUnital.component_mem_unitallyPositiveSubmodule {f : AInfinityHom AA BB}
    (hf : f.IsStrictlyUnital hA hB) (n : ℕ) (x : Fin n → A)
    (hx : ∀ i, x i ∈ AA.unitallyPositiveSubmodule eA) :
    f.component n x ∈ BB.unitallyPositiveSubmodule eB := by
  rcases n with _ | _ | n
  · simp
  · have h1 : f.component 1 x = f.linearPart (x 0) := by
      rw [component_apply f 1 one_pos, linearPart_apply]; congr 1; rw [ofLetter_eq_of_tprod]
      exact of_tprod_congr R A one_pos rfl fun i ↦ by rw [Fin.fin_one_eq_zero i]; simp
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hx 0)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [h1, ← huv, map_add, map_smul, hf.map_unit]
    refine Submodule.add_mem _ (Submodule.smul_mem _ r (BB.mem_unitallyPositiveSubmodule_self eB))
      (Submodule.mem_sup_right ?_)
    clear h1 huv hx; induction hv using Submodule.iSup_induction' with
    | mem p w hw =>
      exact le_iSup (fun q : {q : ℤ // 0 < q} ↦ BB.grading.piece q.val) p
        (by simpa using f.isHomogeneous_linearPart.map_mem hw)
    | zero => simp
    | add _ _ _ _ ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  · refine Submodule.mem_sup_right (AA.multilinear_mem_of_unitallyPositive (GB := BB.grading)
      (f.component (n + 2)) (fun y hy ↦ hf.component_eq_zero (by omega) y hy)
      (fun d y hd hy ↦ ?_) x hx)
    have hsum : (n + 2 : ℤ) ≤ ∑ i : Fin (n + 2), d i :=
      (by simp : (n + 2 : ℤ) = ∑ _ : Fin (n + 2), (1 : ℤ)).trans_le
        (Finset.sum_le_sum fun i _ ↦ by linarith [hd i])
    exact le_iSup (fun q : {q : ℤ // 0 < q} ↦ BB.grading.piece q.val) ⟨_, by omega⟩
      ((f.isHomogeneous_component (n + 2)).map_mem d y hy)

private theorem IsStrictlyUnital.taylor_map_mem_unitallyPositiveSubmodule {f : AInfinityHom AA BB}
    (hf : f.IsStrictlyUnital hA hB) (z : ReducedTensorWords R (AA.unitallyPositiveSubmodule eA)) :
    f.taylor (ReducedTensorWords.map (R := R) (AA.unitallyPositiveSubmodule eA).subtype z) ∈
      BB.unitallyPositiveSubmodule eB := by
  classical
  let U : Submodule R (ReducedTensorWords R (AA.unitallyPositiveSubmodule eA)) :=
    (BB.unitallyPositiveSubmodule eB).comap
      (f.taylor ∘ₗ ReducedTensorWords.map (R := R) (AA.unitallyPositiveSubmodule eA).subtype)
  have hspan : U.mkQ = 0 := linearMap_ext R _ fun n x ↦ by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change f.taylor (ReducedTensorWords.map (R := R) (AA.unitallyPositiveSubmodule eA).subtype
      (of R _ n (PiTensorProduct.tprod R x))) ∈ BB.unitallyPositiveSubmodule eB
    rw [map_of_tprod]
    let y : Fin n.val → A := fun i ↦ AA.grading.koszulTwist ((n.val : ℤ) - 1 - i) (x i : A)
    have hy (i : Fin n.val) : y i ∈ AA.unitallyPositiveSubmodule eA := by
      rw [show y i = ∑ q ∈ (DirectSum.decompose AA.grading.piece (x i : A)).support,
          AA.grading.koszulTwist ((n.val : ℤ) - 1 - i)
            (DirectSum.decompose AA.grading.piece (x i : A) q : A) by
        rw [← map_sum, DirectSum.sum_support_decompose]]
      refine Submodule.sum_mem _ fun q _ ↦ ?_
      rw [AA.grading.koszulTwist_apply_of_mem (DirectSum.decompose AA.grading.piece
        (x i : A) q).property]
      exact Submodule.smul_mem _ _
        (AA.isHomogeneous_unitallyPositiveSubmodule hA.degree_zero q (x i).property)
    have hcomp := hf.component_mem_unitallyPositiveSubmodule n.val y hy
    rw [component_apply f n.val n.property] at hcomp
    rwa [show (fun i : Fin n.val ↦ (AA.unitallyPositiveSubmodule eA).subtype (x i)) =
        fun i : Fin n.val ↦ AA.grading.koszulTwist ((n.val : ℤ) - 1 - i) (y i) from
      funext fun i ↦ by simp [y, AA.grading.koszulTwist_koszulTwist]]
  have hz0 := LinearMap.congr_fun hspan z
  rwa [Submodule.mkQ_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hz0

/-- Restriction of a strictly unital `A∞` morphism to unitally positive subalgebras. -/
noncomputable def IsStrictlyUnital.restrictUnitallyPositive {f : AInfinityHom AA BB}
    (hf : f.IsStrictlyUnital hA hB) :
    AInfinityHom (AA.unitallyPositiveAlgebra hA) (BB.unitallyPositiveAlgebra hB) :=
  AInfinityHom.ofTaylor
    (LinearMap.codRestrict (BB.unitallyPositiveSubmodule eB)
      (f.taylor ∘ₗ ReducedTensorWords.map (R := R) (AA.unitallyPositiveSubmodule eA).subtype)
      hf.taylor_map_mem_unitallyPositiveSubmodule)
    (by
      rw [LinearMap.isHomogeneous_def]; intro p z hz
      rw [add_zero, InternalGrading.shift_piece, AInfinityAlgebra.unitallyPositiveAlgebra_grading,
        AInfinityAlgebra.mem_unitallyPositiveGrading_piece]
      have hmap := (AA.unitallyPositiveInclusion hA).isHomogeneous_barMap.map_mem hz
      rw [AInfinityStrictHom.barMap_def, add_zero,
        show (AA.unitallyPositiveInclusion hA).toLinearMap =
          (AA.unitallyPositiveSubmodule eA).subtype from rfl] at hmap
      simpa only [add_zero, InternalGrading.shift_piece, LinearMap.codRestrict_apply,
        LinearMap.comp_apply] using f.isHomogeneous_taylor.map_mem hmap)
    (by
      let iA := AA.unitallyPositiveInclusion hA; let iB := BB.unitallyPositiveInclusion hB
      let g := LinearMap.codRestrict (BB.unitallyPositiveSubmodule eB)
        (f.taylor ∘ₗ ReducedTensorWords.map (R := R) (AA.unitallyPositiveSubmodule eA).subtype)
        hf.taylor_map_mem_unitallyPositiveSubmodule
      have hcomm : ReducedTensorWords.map (R := R) iB.toLinearMap ∘ₗ
          coalgHom R g = f.barMap ∘ₗ iA.barMap :=
        ((isCoalgHom_map _).comp (isCoalgHom_coalgHom g)).eq_of_letter_comp_eq
          (f.isCoalgHom_barMap.comp (by rw [iA.barMap_def]; exact isCoalgHom_map _))
          (by rw [← LinearMap.comp_assoc, letter_comp_map, LinearMap.comp_assoc,
            letter_comp_coalgHom, ← LinearMap.comp_assoc, ← taylor_def, iA.barMap_def]; rfl)
      have hB_eq : iB.toLinearMap ∘ₗ (BB.unitallyPositiveAlgebra hB).taylor =
          BB.taylor ∘ₗ iB.barMap := by
        rw [← (BB.unitallyPositiveAlgebra hB).letter_comp_barDifferential, ← LinearMap.comp_assoc,
          ← letter_comp_map, LinearMap.comp_assoc, ← iB.barMap_def,
          ← iB.barDifferential_comp_barMap, ← LinearMap.comp_assoc, BB.letter_comp_barDifferential]
      refine LinearMap.ext fun z ↦ Subtype.ext ?_
      have hB_t := LinearMap.congr_fun hB_eq (coalgHom R g z)
      have hA_d := LinearMap.congr_fun iA.barDifferential_comp_barMap z
      have hcz := LinearMap.congr_fun hcomm z
      have hft := LinearMap.congr_fun f.taylor_comp_barMap (iA.barMap z)
      simp only [LinearMap.comp_apply] at hB_t hA_d hcz hft ⊢
      change iB.toLinearMap ((BB.unitallyPositiveAlgebra hB).taylor (coalgHom R g z)) =
        f.taylor (ReducedTensorWords.map (R := R) (AA.unitallyPositiveSubmodule eA).subtype
          ((AA.unitallyPositiveAlgebra hA).barDifferential z))
      rw [hB_t, iB.barMap_def, hcz, hft, hA_d, iA.barMap_def]; rfl)

/-- The restricted morphism commutes with the canonical inclusions. -/
theorem IsStrictlyUnital.unitallyPositiveInclusion_comp_restrictUnitallyPositive
    {f : AInfinityHom AA BB} (hf : f.IsStrictlyUnital hA hB) :
    (BB.unitallyPositiveInclusion hB).toAInfinityHom.comp hf.restrictUnitallyPositive =
      f.comp (AA.unitallyPositiveInclusion hA).toAInfinityHom := by
  apply AInfinityHom.ext; rw [AInfinityStrictHom.taylor_toAInfinityHom_comp, taylor_comp,
    IsStrictlyUnital.restrictUnitallyPositive, taylor_ofTaylor,
    AInfinityStrictHom.barMap_toAInfinityHom, AInfinityStrictHom.barMap_def]; rfl

theorem coe_linearPart_restrictUnitallyPositive {f : AInfinityHom AA BB}
    (hf : f.IsStrictlyUnital hA hB) (x : AA.unitallyPositiveSubmodule eA) :
    ((hf.restrictUnitallyPositive.linearPart x : BB.unitallyPositiveSubmodule eB) : B) =
      f.linearPart (x : A) := by
  simpa only [linearPart_comp, LinearMap.comp_apply, AInfinityStrictHom.linearPart_toAInfinityHom,
    AInfinityStrictHom.coe_toLinearMap, AInfinityAlgebra.coe_unitallyPositiveInclusion] using
    LinearMap.congr_fun (congrArg linearPart
      hf.unitallyPositiveInclusion_comp_restrictUnitallyPositive) x

@[simp] theorem coe_component_restrictUnitallyPositive {f : AInfinityHom AA BB}
    (hf : f.IsStrictlyUnital hA hB) (n : ℕ) (x : Fin n → AA.unitallyPositiveSubmodule eA) :
    ((hf.restrictUnitallyPositive.component n x : BB.unitallyPositiveSubmodule eB) : B) =
      f.component n (fun i ↦ (x i : A)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have h := MultilinearMap.congr_fun
      (congrArg (fun φ : AInfinityHom (AA.unitallyPositiveAlgebra hA) BB ↦ φ.component n)
        hf.unitallyPositiveInclusion_comp_restrictUnitallyPositive) x
    rw [component_comp_of_isStrict_outer (isStrict_toAInfinityHom _),
      component_comp_of_isStrict_inner (isStrict_toAInfinityHom _)] at h
    simpa [AInfinityStrictHom.linearPart_toAInfinityHom] using h

/-- Restricting a strictly unital `A∞` morphism yields a strictly unital `A∞` morphism. -/
theorem IsStrictlyUnital.isStrictlyUnital_restrictUnitallyPositive {f : AInfinityHom AA BB}
    (hf : f.IsStrictlyUnital hA hB) :
    hf.restrictUnitallyPositive.IsStrictlyUnital
      (AA.strictUnit_unitallyPositiveAlgebra hA) (BB.strictUnit_unitallyPositiveAlgebra hB) where
  map_unit := Subtype.ext <| by rw [coe_linearPart_restrictUnitallyPositive]; exact hf.map_unit
  component_eq_zero {n} hn x := fun ⟨i, hi⟩ ↦ Subtype.ext <| by
    rw [coe_component_restrictUnitallyPositive, Submodule.coe_zero]
    exact hf.component_eq_zero hn (fun j ↦ (x j : A)) ⟨i, congrArg Subtype.val hi⟩

private theorem taylor_restrictUnitallyPositive_coe {f : AInfinityHom AA BB}
    (hf : f.IsStrictlyUnital hA hB) (z : ReducedTensorWords R (AA.unitallyPositiveSubmodule eA)) :
    ((hf.restrictUnitallyPositive.taylor z : BB.unitallyPositiveSubmodule eB) : B) =
      f.taylor ((AA.unitallyPositiveInclusion hA).toAInfinityHom.barMap z) := by
  have h := LinearMap.congr_fun (congrArg taylor
    hf.unitallyPositiveInclusion_comp_restrictUnitallyPositive) z
  rwa [AInfinityStrictHom.taylor_toAInfinityHom_comp, taylor_comp, LinearMap.comp_apply,
    LinearMap.comp_apply] at h

/-- Restricting the identity `A∞` morphism gives the identity on `unitallyPositiveAlgebra`. -/
@[simp] theorem restrictUnitallyPositive_id (hA : AA.StrictUnit eA) :
    (isStrictlyUnital_id hA).restrictUnitallyPositive =
      AInfinityHom.id (AA.unitallyPositiveAlgebra hA) :=
  AInfinityHom.ext <| LinearMap.ext fun z ↦ Subtype.ext <| by
    rw [taylor_restrictUnitallyPositive_coe, taylor_id, taylor_id,
      AInfinityStrictHom.barMap_toAInfinityHom, AInfinityStrictHom.barMap_def,
      ← LinearMap.comp_apply, letter_comp_map, LinearMap.comp_apply]; rfl

/-- Restriction to unitally positive subalgebras preserves composition. -/
theorem restrictUnitallyPositive_comp {g : AInfinityHom BB CC} {f : AInfinityHom AA BB}
    (hg : g.IsStrictlyUnital hB hC) (hf : f.IsStrictlyUnital hA hB) :
    (hg.comp hf).restrictUnitallyPositive =
      hg.restrictUnitallyPositive.comp hf.restrictUnitallyPositive :=
  AInfinityHom.ext <| LinearMap.ext fun z ↦ Subtype.ext <| by
    have h3 := LinearMap.congr_fun (congrArg barMap
      hf.unitallyPositiveInclusion_comp_restrictUnitallyPositive) z
    simp only [barMap_comp, LinearMap.comp_apply] at h3
    rw [taylor_comp, LinearMap.comp_apply, taylor_restrictUnitallyPositive_coe,
      taylor_restrictUnitallyPositive_coe, taylor_comp, LinearMap.comp_apply, ← h3]

/-- Restricting a strictly unital `A∞` isomorphism yields an `A∞` isomorphism. -/
theorem IsStrictlyUnital.isIso_restrictUnitallyPositive {f : AInfinityHom AA BB}
    (hf : f.IsStrictlyUnital hA hB) (hiso : f.IsIso) :
    hf.restrictUnitallyPositive.IsIso := by
  have hb := hiso.linearPart_bijective; have hg := hf.inverse hb
  refine (isIso_def _).2 ⟨hg.restrictUnitallyPositive, ?_, ?_⟩
  · rw [← restrictUnitallyPositive_comp hg hf, ← restrictUnitallyPositive_id hA]
    exact AInfinityHom.ext <| LinearMap.ext fun z ↦ Subtype.ext <| by
      rw [taylor_restrictUnitallyPositive_coe, taylor_restrictUnitallyPositive_coe,
        f.inverse_comp_cancel hb]
  · rw [← restrictUnitallyPositive_comp hf hg, ← restrictUnitallyPositive_id hB]
    exact AInfinityHom.ext <| LinearMap.ext fun z ↦ Subtype.ext <| by
      rw [taylor_restrictUnitallyPositive_coe, taylor_restrictUnitallyPositive_coe,
        f.comp_inverse_cancel hb]

/-- Between minimal strictly unital `A∞` algebras, the unitally positive restriction of a strictly
unital quasi-isomorphism is an `A∞` isomorphism. -/
theorem IsStrictlyUnital.isIso_restrictUnitallyPositive_of_isQuasiIso
    (hminA : AA.IsMinimal) (hminB : BB.IsMinimal) {f : AInfinityHom AA BB}
    (hf : f.IsStrictlyUnital hA hB) (hqi : f.IsQuasiIso) :
    hf.restrictUnitallyPositive.IsIso :=
  hf.isIso_restrictUnitallyPositive (hqi.isIso hminA hminB)

end RestrictUnitallyPositive

end AInfinityHom

end TauCeti
