module

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Weyl's Unitary Trick, Cyclic Rigidity, and the $\mathrm{Sp}(1) \to \mathrm{SO}(S^2)$ Double Cover

Establishes:
1. Weyl's unitary trick for finite subgroups of `Matrix.GeneralLinearGroup (Fin 2) ℂ`
   (`Matrix.exists_conj_mem_unitaryGroup_of_finite`,
   `Matrix.exists_conj_mem_specialUnitaryGroup_of_finite`).
2. Canonical cyclic subgroups `Quaternion.cyclicUnitarySubgroup n ≤ unitary ℍ[ℝ]` and rigidity
   on the `i`-circle (`Quaternion.eq_cyclicUnitarySubgroup_of_imJ_eq_zero_of_imK_eq_zero`).
3. Exact normalizer `N(Q₈) = O*` in `unitary ℍ[ℝ]`
   (`Quaternion.normalizer_binaryDihedralUnitarySubgroup_two`).
4. The `unitSphereRotHom : unitary ℍ[ℝ] →* Equiv.Perm {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}`
   double cover with kernel `{±1}`, fixed-pole pairs, and cyclic/dihedral/tetrahedral/normal-`V₄`
   conjugacy rigidity lemmas.

All results are proved under standard Lean axioms.; Klein (1884, Ch. I); Conway–Smith (2003, §§3.3,
4.1–4.3).

## References

* José Luis Cisneros-Molina, Meral Tosun, *McKay quivers of small finite subgroups of
  $GL(2,\mathbb{C})$*, arXiv:2507.23171 (2025) (source licensed under CC BY 4.0).
-/

public section
open scoped Matrix Real Quaternion RealInnerProductSpace

/-! ### 1. Weyl's Unitary Trick in `GL(2, ℂ)` -/
namespace Matrix
private abbrev GL2 := Matrix.GeneralLinearGroup (Fin 2) ℂ

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

/-- **Weyl's unitary trick in `GL(2, ℂ)`**: every finite subgroup of
`Matrix.GeneralLinearGroup (Fin 2) ℂ` is conjugate in `GL(2, ℂ)` to a subgroup of
`Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem exists_conj_mem_unitaryGroup_of_finite
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)) [Finite G] :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ, ∀ g ∈ G,
      ((P⁻¹ * g * P : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.unitaryGroup (Fin 2) ℂ := by
  classical
  let _ := Fintype.ofFinite G; let M : G → M2 := fun x ↦ x.val
  let H : M2 := ∑ x : G, star (M x) * M x
  have hH (g) (hg : g ∈ G) : star (g : M2) * H * (g : M2) = H := by
    rw [show star (g : M2) * H * (g : M2) = ∑ x : G, star (M x * M ⟨g, hg⟩) *
        (M x * M ⟨g, hg⟩) by
      simp only [H, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by simp only [M, star_mul, mul_assoc]]
    simpa [H, M] using Equiv.sum_comp (Equiv.mulRight (⟨g, hg⟩ : G)) fun y ↦ star (M y) * M y
  let ns := Complex.normSq
  let a := ∑ x : G, (ns (M x 0 0) + ns (M x 1 0))
  let d := ∑ x : G, (ns (M x 0 1) + ns (M x 1 1))
  let b := H 0 1; let s := a * d - ns b
  have hsm (z : ℂ) : star z * z = ns z := by
    simpa [Complex.star_def, mul_comm] using Complex.mul_conj z
  have hdiag (i : Fin 2) : H i i = ∑ x : G, (ns (M x 0 i) + ns (M x 1 i)) := by
    change (∑ x : G, star (M x) * M x) i i = ((∑ x : G, (ns (M x 0 i) + ns (M x 1 i)) : ℝ) : ℂ)
    rw [Matrix.sum_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.ofReal_add]
    rw [hsm, hsm]
  have ha_c : H 0 0 = (a : ℂ) := hdiag 0
  have hd_c : H 1 1 = (d : ℂ) := hdiag 1
  have hH10 : H 1 0 = star b := by
    simpa [b, Matrix.star_apply] using (congrFun (congrFun (by simp [H] : star H = H) 1) 0).symm
  have nn (z w : ℂ) : 0 ≤ ns z + ns w :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one <| by
    have h1 := Finset.single_le_sum (f := fun x : G ↦ ns (M x 0 0) + ns (M x 1 0))
      (fun _ _ ↦ nn _ _) (Finset.mem_univ (1 : G))
    simpa [M, ns] using h1
  have hs_pos : 0 < s := by
    let f (x : G) := ns (M x 0 0 * (-b) + M x 0 1 * a) + ns (M x 1 0 * (-b) + M x 1 1 * a)
    have hq : ((∑ x : G, f x : ℝ) : ℂ) = ((a * s : ℝ) : ℂ) := by
      simp_rw [Complex.ofReal_sum, show ∀ x : G, (f x : ℂ) =
        star (-b) * ((star (M x) * M x) 0 0 * (-b) + (star (M x) * M x) 0 1 * a) +
        a * ((star (M x) * M x) 1 0 * (-b) + (star (M x) * M x) 1 1 * a) from fun x ↦ by
          rw [Complex.ofReal_add, ← hsm, ← hsm]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring]
      trans star (-b) * (H 0 0 * (-b) + H 0 1 * a) + a * (H 1 0 * (-b) + H 1 1 * a)
      · simp [H, Matrix.sum_apply, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      · rw [ha_c, hH10, hd_c, star_neg]; dsimp only [s, b]
        rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, ← hsm]; ring
    have hge : a ^ 2 ≤ a * s := (Complex.ofReal_injective hq) ▸
      (by simp [f, M, ns, Complex.normSq_ofReal]; nlinarith [Complex.normSq_nonneg b] :
        a ^ 2 ≤ f 1).trans (Finset.single_le_sum (f := f) (fun _ _ ↦ nn _ _)
        (Finset.mem_univ (1 : G)))
    nlinarith
  have hsa : 0 < s / a := div_pos hs_pos ha_pos
  have hsqa : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha_pos).ne'
  have hsqsa : (Real.sqrt (s / a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsa).ne'
  let Q : M2 :=
    Matrix.of ![![(Real.sqrt a : ℂ), b / (Real.sqrt a : ℂ)], ![0, (Real.sqrt (s / a) : ℂ)]]
  have hQQ : star Q * Q = H := by
    have h1 : (Real.sqrt a : ℂ) * Real.sqrt a = a := by exact_mod_cast Real.mul_self_sqrt ha_pos.le
    have h2 : (Real.sqrt (s / a) : ℂ) * Real.sqrt (s / a) = (s / a : ℝ) := by
      exact_mod_cast Real.mul_self_sqrt hsa.le
    have h4 : (starRingEnd ℂ b * b) / (a : ℂ) + ((s / a : ℝ) : ℂ) = (d : ℂ) := by
      have haR : (a : ℝ) ≠ 0 := ha_pos.ne'
      rw [← Complex.star_def, hsm]; simp only [s]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr haR]; ring
    have hm00 : (star Q * Q) 0 0 = H 0 0 := by
      rw [ha_c, ← h1]; simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    have hm01 : (star Q * Q) 0 1 = H 0 1 := by
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, mul_div_cancel₀ b hsqa, b]
    have hm10 : (star Q * Q) 1 0 = H 1 0 := by
      rw [hH10, Complex.star_def]
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, b, div_mul_cancel₀ _ hsqa]
    have hm11 : (star Q * Q) 1 1 = H 1 1 := by
      rw [hd_c, ← h4]
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, div_mul_div_comm, h1, h2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hm00, hm01, hm10, hm11]
  let Q_gl := Matrix.GeneralLinearGroup.mk'' Q
    (by rw [isUnit_iff_ne_zero, Matrix.det_fin_two]; simp [Q, mul_ne_zero hsqa hsqsa])
  refine ⟨Q_gl⁻¹, fun g hg ↦ Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  set Pm := (Q_gl⁻¹ : M2); set Gm := (g : M2)
  have hQP : Q * Pm = 1 := congrArg Units.val (mul_inv_cancel Q_gl)
  rw [show (((Q_gl⁻¹)⁻¹ * g * Q_gl⁻¹ : GL2) : M2) = Q * Gm * Pm by simp [Q_gl, Pm, Gm]]
  calc star (Q * Gm * Pm) * (Q * Gm * Pm) = star Pm * (star Gm * H * Gm) * Pm := by
        rw [← hQQ]; simp [star_mul, mul_assoc]
    _ = star (Q * Pm) * (Q * Pm) := by rw [hH g hg, ← hQQ]; simp only [star_mul, mul_assoc]
    _ = 1 := by rw [hQP, star_one, one_mul]

/-- **Weyl's unitary trick for determinant-one finite subgroups**: every finite subgroup of
`GL(2, ℂ)` with determinant `1` is conjugate in `GL(2, ℂ)` to a subgroup of `SU(2)`. -/
theorem exists_conj_mem_specialUnitaryGroup_of_finite
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℂ)) [Finite G]
    (hdet : ∀ g ∈ G,
      ((g : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ, ∀ g ∈ G,
      ((P⁻¹ * g * P : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨P, hP⟩ := exists_conj_mem_unitaryGroup_of_finite G
  refine ⟨P, fun g hg ↦ Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hP g hg, ?_⟩⟩
  have hPi : ((P⁻¹ : GL2) : M2).det * ((P : GL2) : M2).det = 1 := by rw [← Matrix.det_mul]; simp
  simp only [Units.val_mul, Matrix.det_mul, hdet g hg, mul_one, hPi]
end Matrix

/-! ### 2. Standard Cyclic Subgroups of `unitary ℍ[ℝ]` and `i`-Circle Rigidity -/
namespace Quaternion
private abbrev UQ := unitary ℍ[ℝ]

private noncomputable abbrev toSU := unitaryEquivSpecialUnitaryGroup

private noncomputable abbrev torE := TauCeti.SU2.torusExp

private noncomputable abbrev Q8 := binaryDihedralUnitarySubgroup 2

private noncomputable abbrev Tst := binaryTetrahedralSubgroup

private noncomputable abbrev Ost := binaryOctahedralSubgroup

private noncomputable abbrev octG := octahedralGen

private noncomputable abbrev rot2 := binaryDihedralUnitaryRotation

/-- Canonical generator `cos (2π / n) + sin (2π / n) i` of the standard cyclic subgroup of
order `n` in `unitary ℍ[ℝ]`. -/
noncomputable def cyclicUnitaryGenerator (n : ℕ) : unitary ℍ[ℝ] :=
  ⟨⟨Real.cos (2 * Real.pi / n), Real.sin (2 * Real.pi / n), 0, 0⟩,
    (mem_unitary_iff_normSq_eq_one _).mpr
      (by simp only [normSq_def']; linarith [Real.cos_sq_add_sin_sq (2 * Real.pi / n)])⟩

@[simp] theorem coe_cyclicUnitaryGenerator (n : ℕ) : (cyclicUnitaryGenerator n : ℍ[ℝ]) =
    ⟨Real.cos (2 * Real.pi / n), Real.sin (2 * Real.pi / n), 0, 0⟩ := (rfl)

/-- **Standard cyclic subgroup `C_n` of `unitary ℍ[ℝ]`**, generated by
`cyclicUnitaryGenerator n`. -/
noncomputable def cyclicUnitarySubgroup (n : ℕ) : Subgroup (unitary ℍ[ℝ]) :=
  Subgroup.zpowers (cyclicUnitaryGenerator n)

private noncomputable abbrev cycU := cyclicUnitarySubgroup

private noncomputable abbrev cycG := cyclicUnitaryGenerator

theorem cyclicUnitarySubgroup_def (n : ℕ) :
    cyclicUnitarySubgroup n = Subgroup.zpowers (cyclicUnitaryGenerator n) := (rfl)

/-- `cyclicUnitarySubgroup n` equals `Subgroup.closure {cyclicUnitaryGenerator n}`. -/
theorem cyclicUnitarySubgroup_eq_closure (n : ℕ) :
    cyclicUnitarySubgroup n = Subgroup.closure {cyclicUnitaryGenerator n} :=
  Subgroup.zpowers_eq_closure _

@[simp] theorem cyclicUnitaryGenerator_mem (n : ℕ) :
    cyclicUnitaryGenerator n ∈ cyclicUnitarySubgroup n := Subgroup.mem_zpowers _

/-- Every standard cyclic subgroup `cyclicUnitarySubgroup n` is cyclic. -/
instance instIsCyclicCyclicUnitarySubgroup (n : ℕ) : IsCyclic (cyclicUnitarySubgroup n) :=
  inferInstanceAs (IsCyclic (Subgroup.zpowers (cyclicUnitaryGenerator n)))

@[simp] theorem unitaryEquivSpecialUnitaryGroup_cyclicUnitaryGenerator (n : ℕ) :
    unitaryEquivSpecialUnitaryGroup (cyclicUnitaryGenerator n) =
      TauCeti.SU2.torusExp (2 * Real.pi / n) := by
  ext i j; rw [coe_unitaryEquivSpecialUnitaryGroup_apply, coe_cyclicUnitaryGenerator,
    TauCeti.SU2.coe_torusExp, toComplexMatrix_apply]; set θ : ℝ := 2 * Real.pi / n
  have h2 : Complex.exp (-((θ : ℂ) * Complex.I)) = Real.cos θ - Real.sin θ * Complex.I := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  fin_cases i <;> fin_cases j <;> simp [Complex.exp_mul_I, h2, sub_eq_add_neg]

/-- Matrix entries of `unitaryEquivSpecialUnitaryGroup (cyclicUnitaryGenerator n)`. -/
theorem coe_unitaryEquivSpecialUnitaryGroup_cyclicUnitaryGenerator (n : ℕ) :
    (unitaryEquivSpecialUnitaryGroup (cyclicUnitaryGenerator n) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I / n),
        Complex.exp (-(2 * Real.pi * Complex.I / n))] := by
  rw [unitaryEquivSpecialUnitaryGroup_cyclicUnitaryGenerator, TauCeti.SU2.coe_torusExp]
  congr 1; ext i; fin_cases i <;>
    simp [show (2 : ℂ) * Real.pi / n * Complex.I = 2 * Real.pi * Complex.I / n by ring]

private lemma torusExp_zpow (θ : ℝ) (k : ℤ) : torE θ ^ k = torE ((k : ℝ) * θ) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [zpow_add_one, ih, ← TauCeti.SU2.torusExp_add]; congr 1; push_cast; ring
  | pred m ih =>
    rw [zpow_sub_one, ih, ← TauCeti.SU2.torusExp_neg, ← TauCeti.SU2.torusExp_add]
    congr 1; push_cast; ring

private lemma map_cycG_pow (n m : ℕ) :
    toSU (cycG n ^ m) = torE ((m : ℝ) * (2 * Real.pi / n)) := by
  rw [map_pow, unitaryEquivSpecialUnitaryGroup_cyclicUnitaryGenerator]
  simpa using torusExp_zpow (2 * Real.pi / n) (m : ℤ)

/-- Real part of `cyclicUnitaryGenerator n ^ m` equals `cos (m * (2π / n))`. -/
theorem re_cyclicUnitaryGenerator_pow (n m : ℕ) :
    ((cyclicUnitaryGenerator n ^ m : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
      Real.cos ((m : ℝ) * (2 * Real.pi / n)) := by
  have h := congrArg (fun g : TauCeti.SU2 ↦ ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re)
    (map_cycG_pow n m)
  rw [coe_unitaryEquivSpecialUnitaryGroup_apply, TauCeti.SU2.coe_torusExp,
    toComplexMatrix_apply] at h
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.diagonal_apply_eq, Complex.add_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, sub_self, add_zero] at h
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- For `0 < n`, `cyclicUnitaryGenerator n` has exact multiplicative order `n`. -/
theorem orderOf_cyclicUnitaryGenerator {n : ℕ} (hn : 0 < n) :
    orderOf (cyclicUnitaryGenerator n) = n := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine (orderOf_eq_iff hn).mpr ⟨toSU.injective ?_, fun m hm hpos hm1 ↦ ?_⟩
  · rw [map_cycG_pow, mul_div_cancel₀ _ hnR, map_one]
    exact TauCeti.SU2.torusExp_eq_one_iff.mpr ⟨1, by ring⟩
  obtain ⟨k, hk⟩ := TauCeti.SU2.torusExp_eq_one_iff.mp (by
    simpa [map_cycG_pow] using congrArg toSU hm1)
  have hmul : (m : ℝ) / n = k := mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
    (by linarith [(show (m : ℝ) / n * (2 * Real.pi) = m * (2 * Real.pi / n) by ring)])
  have hmZ : (m : ℤ) = k * n := by exact_mod_cast (div_eq_iff hnR).mp hmul
  have : 0 < k := by by_contra! hle; nlinarith
  have : (n : ℤ) ≤ m := by nlinarith
  omega

/-- For `0 < n`, `cyclicUnitarySubgroup n` has cardinality `n`. -/
@[simp] theorem natCard_cyclicUnitarySubgroup {n : ℕ} (hn : 0 < n) :
    Nat.card (cyclicUnitarySubgroup n) = n := by
  rw [cyclicUnitarySubgroup_def, Nat.card_zpowers, orderOf_cyclicUnitaryGenerator hn]

@[simp] theorem cyclicUnitarySubgroup_zero : cyclicUnitarySubgroup 0 = ⊥ := by
  rw [cyclicUnitarySubgroup_def, Subgroup.zpowers_eq_bot]; ext <;> simp

@[simp] theorem cyclicUnitarySubgroup_one : cyclicUnitarySubgroup 1 = ⊥ := by
  rw [cyclicUnitarySubgroup_def, Subgroup.zpowers_eq_bot]; ext <;> simp

/-- Every `cyclicUnitarySubgroup n` is finite. -/
instance instFiniteCyclicUnitarySubgroup (n : ℕ) : Finite (cyclicUnitarySubgroup n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cyclicUnitarySubgroup_zero]; infer_instance
  · exact Nat.finite_of_card_ne_zero (by rw [natCard_cyclicUnitarySubgroup hn]; exact hn.ne')

/-- Image of `cyclicUnitarySubgroup n` in `Matrix.specialUnitaryGroup (Fin 2) ℂ` under
`unitaryEquivSpecialUnitaryGroup`. -/
theorem map_unitaryEquivSpecialUnitaryGroup_cyclicUnitarySubgroup (n : ℕ) :
    (cyclicUnitarySubgroup n).map unitaryEquivSpecialUnitaryGroup.toMonoidHom =
      Subgroup.zpowers (TauCeti.SU2.torusExp (2 * Real.pi / n)) := by
  rw [cyclicUnitarySubgroup_def, MonoidHom.map_zpowers, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, unitaryEquivSpecialUnitaryGroup_cyclicUnitaryGenerator]

/-- Image of `binaryDihedralUnitarySubgroup n` in `Matrix.specialUnitaryGroup (Fin 2) ℂ` under
`unitaryEquivSpecialUnitaryGroup` is `TauCeti.SU2.binaryDihedralSubgroup n`. -/
theorem map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup
    (n : ℕ) [NeZero n] :
    (binaryDihedralUnitarySubgroup n).map unitaryEquivSpecialUnitaryGroup.toMonoidHom =
      TauCeti.SU2.binaryDihedralSubgroup n := by
  rw [binaryDihedralUnitarySubgroup_def, Subgroup.map_comap_eq_self]
  exact fun g _ ↦ ⟨toSU.symm g, toSU.apply_symm_apply g⟩

private lemma exists_torusExp_of_imJ_imK {q : UQ}
    (hj : (q : ℍ[ℝ]).imJ = 0) (hk : (q : ℍ[ℝ]).imK = 0) : ∃ θ : ℝ, toSU q = torE θ :=
  TauCeti.SU2.mem_torus_iff_exists_torusExp.mp <| TauCeti.SU2.mem_torus_iff.mpr fun i l _ ↦ by
    rw [coe_unitaryEquivSpecialUnitaryGroup_apply, toComplexMatrix_apply]
    fin_cases i <;> fin_cases l <;> simp_all

/-- **Rigidity of finite subgroups of the `i`-circle**: every finite subgroup `Γ` of
`{q : unitary ℍ[ℝ] | (q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0}` equals
`cyclicUnitarySubgroup (Nat.card Γ)`. -/
theorem eq_cyclicUnitarySubgroup_of_imJ_eq_zero_of_imK_eq_zero
    (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ]
    (hΓ : ∀ q ∈ Γ, (q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0) :
    Γ = cyclicUnitarySubgroup (Nat.card Γ) := by
  set n := Nat.card Γ; have hn : 0 < n := Nat.card_pos
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine Subgroup.eq_of_le_of_card_ge (fun q hq ↦ ?_) (by rw [natCard_cyclicUnitarySubgroup hn])
  obtain ⟨θ, hθ⟩ := exists_torusExp_of_imJ_imK (hΓ q hq).1 (hΓ q hq).2
  have hqn : q ^ n = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨q, hq⟩ : Γ)))
  have h1 : torE ((n : ℝ) * θ) = 1 := by
    rw [show torE ((n : ℝ) * θ) = torE θ ^ n by simpa using (torusExp_zpow θ (n : ℤ)).symm,
      ← hθ, ← map_pow, hqn, map_one]
  obtain ⟨m, hm⟩ := TauCeti.SU2.torusExp_eq_one_iff.mp h1
  have hθ_eq : θ = (m : ℝ) * (2 * Real.pi / n) := mul_left_cancel₀ hnR (by rw [hm]; field_simp)
  exact (toSU.injective (by rw [map_zpow, unitaryEquivSpecialUnitaryGroup_cyclicUnitaryGenerator,
    torusExp_zpow, ← hθ_eq, hθ]) : q = cycG n ^ m) ▸ Subgroup.zpow_mem_zpowers _ m

private lemma unitary_normSq (q : UQ) : normSq (q : ℍ[ℝ]) = 1 :=
  (mem_unitary_iff_normSq_eq_one _).mp q.property

private lemma unitary_conj_val (u q : UQ) :
    ((u * q * u⁻¹ : UQ) : ℍ[ℝ]) = (u : ℍ[ℝ]) * (q : ℍ[ℝ]) * star (u : ℍ[ℝ]) := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]

private lemma re_conj_unitary (v u : UQ) : ((v * u * v⁻¹ : UQ) : ℍ[ℝ]).re = (u : ℍ[ℝ]).re := by
  rw [unitary_conj_val, show ((v : ℍ[ℝ]) * (u : ℍ[ℝ]) * star (v : ℍ[ℝ])).re =
    (u : ℍ[ℝ]).re * normSq (v : ℍ[ℝ]) by simp [normSq_def']; ring, unitary_normSq v, mul_one]

private lemma card_map_conj {G : Type*} [Group G] (K : Subgroup G) (u : G) :
    Nat.card (K.map (MulAut.conj u).toMonoidHom) = Nat.card K :=
  Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj u) K).toEquiv.symm

/-! ### 3. Normalizer of `Q₈` in `unitary ℍ[ℝ]` -/
private lemma unitI_mem_Q8 : unitI ∈ Q8 :=
  (show unitI = rot2 2 by ext <;> simp) ▸ binaryDihedralUnitaryRotation_mem 2

private lemma unitK_mem_Q8 : unitK ∈ Q8 :=
  (show unitK = unitI * unitJ by ext <;> simp) ▸
    mul_mem unitI_mem_Q8 (unitJ_mem_binaryDihedralUnitarySubgroup 2)

private lemma conj_neg_unitary (w x : UQ) : w * (-x) * w⁻¹ = -(w * x * w⁻¹) :=
  Subtype.ext (by simp [Unitary.coe_neg])

private lemma mem_Q8_cases {q : UQ} (hq : q ∈ Q8) :
    q = 1 ∨ q = -1 ∨ q = unitI ∨ q = -unitI ∨ q = unitJ ∨ q = -unitJ ∨ q = unitK ∨ q = -unitK := by
  have hr : rot2 2 = unitI := by ext <;> simp
  obtain ⟨m, _, hm⟩ := (TauCeti.SU2.mem_binaryDihedralSubgroup_iff 2).mp
    ((mem_binaryDihedralUnitarySubgroup_iff 2).mp hq)
  rcases hm with hm | hm
  · have h := toSU.injective (hm.trans (Eq.symm (show toSU (unitI ^ m) = _ by
        rw [map_pow, ← hr, unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation])))
    interval_cases m <;> subst h <;>
      simp [pow_succ, Unitary.coe_neg, Subtype.ext_iff, QuaternionAlgebra.ext_iff]
  · have h := toSU.injective (hm.trans (Eq.symm (show toSU (unitJ * unitI ^ m) = _ by
        rw [map_mul, map_pow, unitaryEquivSpecialUnitaryGroup_unitJ, ← hr,
          unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitaryRotation])))
    interval_cases m <;> subst h <;>
      simp [pow_succ, Unitary.coe_neg, Subtype.ext_iff, QuaternionAlgebra.ext_iff]

private lemma conj_Q8_mem_normalizer {s : UQ} (hI : s * unitI * s⁻¹ ∈ Q8)
    (hJ : s * unitJ * s⁻¹ ∈ Q8) : s ∈ Subgroup.normalizer (Q8 : Set UQ) := by
  have hm : Q8.map (MulAut.conj s).toMonoidHom ≤ Q8 := Subgroup.map_le_iff_le_comap.mpr (by
    conv_lhs => rw [show Q8 = Subgroup.closure {rot2 2, unitJ} from
      binaryDihedralUnitarySubgroup_eq_closure 2]
    rw [Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff,
      show rot2 2 = unitI by ext <;> simp]; exact ⟨hI, hJ⟩)
  have heq := Subgroup.eq_of_le_of_card_ge hm (by rw [card_map_conj])
  refine Subgroup.mem_normalizer_iff.mpr fun q ↦ ⟨fun hq ↦ heq ▸ ⟨q, hq, rfl⟩, fun hq ↦ ?_⟩
  obtain ⟨r, hr, hrq⟩ := heq.symm ▸ hq; exact (MulAut.conj s).injective hrq ▸ hr

private lemma mem_Q8_or_mul_inv_octG_of_comm_unitI {v : UQ}
    (hv : v ∈ Subgroup.normalizer (Q8 : Set UQ)) (hcI : v * unitI * v⁻¹ = unitI) :
    v ∈ Q8 ∨ v * octG⁻¹ ∈ Q8 := by
  have hmem {u : UQ} (hJ : (u : ℍ[ℝ]).imJ = 0) (hK : (u : ℍ[ℝ]).imK = 0)
      (hm : (u : ℍ[ℝ]).re * (u : ℍ[ℝ]).imI = 0) : u ∈ Q8 := by
    have hns := unitary_normSq u; rw [normSq_def', hJ, hK] at hns
    rcases mul_eq_zero.mp hm with hr0 | hi0
    · rcases sq_eq_one_iff.mp (by nlinarith : (u : ℍ[ℝ]).imI ^ 2 = 1) with c | c
      exacts [(show u = unitI by ext <;> simp [hr0, c, hJ, hK]) ▸ unitI_mem_Q8,
        (show u = (-1 : UQ) * unitI by ext <;> simp [hr0, c, hJ, hK, Unitary.coe_neg]) ▸
          mul_mem (neg_one_mem_binaryDihedralUnitarySubgroup 2) unitI_mem_Q8]
    · rcases sq_eq_one_iff.mp (by nlinarith : (u : ℍ[ℝ]).re ^ 2 = 1) with c | c
      exacts [(show u = 1 by ext <;> simp [c, hi0, hJ, hK]) ▸ one_mem _,
        (show u = -1 by ext <;> simp [c, hi0, hJ, hK, Unitary.coe_neg]) ▸
          neg_one_mem_binaryDihedralUnitarySubgroup 2]
  have hvc : (v : ℍ[ℝ]) * unitI = unitI * v :=
    congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp hcI)
  have hJ0 : (v : ℍ[ℝ]).imJ = 0 := by
    have := congrArg QuaternionAlgebra.imK hvc; simp at this; linarith
  have hK0 : (v : ℍ[ℝ]).imK = 0 := by
    have := congrArg QuaternionAlgebra.imJ hvc; simp at this; linarith
  set a := (v : ℍ[ℝ]).re; set b := (v : ℍ[ℝ]).imI
  have hvJ : ((v * unitJ * v⁻¹ : UQ) : ℍ[ℝ]) = ⟨0, 0, a ^ 2 - b ^ 2, 2 * (a * b)⟩ := by
    rw [unitary_conj_val]; ext <;> simp [a, b, hJ0, hK0] <;> ring
  have hJK : 2 * (a * b) = 0 ∨ a ^ 2 - b ^ 2 = 0 := by
    rcases mem_Q8_cases ((Subgroup.mem_normalizer_iff.mp hv unitJ).mp
        (unitJ_mem_binaryDihedralUnitarySubgroup 2)) with h | h | h | h | h | h | h | h <;>
      simp [hvJ, Subtype.ext_iff, QuaternionAlgebra.ext_iff, Unitary.coe_neg] at h <;> simp [h]
  rcases hJK with h0 | heq
  · exact .inl (hmem hJ0 hK0 (by linarith))
  · refine .inr (hmem (by simp [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
      coe_octahedralGen, hJ0, hK0]) (by simp [Submonoid.coe_mul, ← Unitary.star_eq_inv,
      Unitary.coe_star, coe_octahedralGen, hJ0, hK0]) ?_)
    rw [show ((v * octG⁻¹ : UQ) : ℍ[ℝ]).re * ((v * octG⁻¹ : UQ) : ℍ[ℝ]).imI =
        -((a ^ 2 - b ^ 2) / 2) by
      simp [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, coe_octahedralGen,
        hJ0, hK0, a, b]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring, heq]; ring

private lemma Tst_le_normalizer_Q8 : Tst ≤ Subgroup.normalizer (Q8 : Set UQ) := fun t ht ↦
  let hc (u) (hu : u ∈ Tst) (r) (hr : r ∈ Q8) : u * r * u⁻¹ ∈ Q8 := Subgroup.mem_subgroupOf.mp
    (ker_binaryTetrahedralCubicHom ▸ (MonoidHom.normal_ker binaryTetrahedralCubicHom).conj_mem
      ⟨r, binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup hr⟩
      (ker_binaryTetrahedralCubicHom.symm ▸ hr) ⟨u, hu⟩)
  Subgroup.mem_normalizer_iff.mpr fun q ↦ ⟨hc t ht q, fun hq ↦ by
    simpa [mul_assoc] using hc t⁻¹ (inv_mem ht) _ hq⟩

/-- **Normalizer of `Q₈` in `unitary ℍ[ℝ]`**: the normalizer of
`binaryDihedralUnitarySubgroup 2` in `unitary ℍ[ℝ]` is `binaryOctahedralSubgroup`. -/
theorem normalizer_binaryDihedralUnitarySubgroup_two :
    Subgroup.normalizer (binaryDihedralUnitarySubgroup 2 : Set (unitary ℍ[ℝ])) =
      binaryOctahedralSubgroup := by
  let NQ := Subgroup.normalizer (Q8 : Set UQ)
  have hQ_T := binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup
  have hQ_O := hQ_T.trans binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup
  have hoct : (octG * unitI * octG⁻¹ = unitI) ∧ (octG * unitJ * octG⁻¹ = unitK) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;>
      · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        ext <;> simp [coe_octahedralGen]; nlinarith [hsq2]
  have hsN : octG ∈ NQ := conj_Q8_mem_normalizer (by rw [hoct.1]; exact unitI_mem_Q8)
    (by rw [hoct.2]; exact unitK_mem_Q8)
  have hON : Ost ≤ NQ := fun q hq ↦ (mem_binaryOctahedralSubgroup_iff.mp hq).elim
    (fun h ↦ Tst_le_normalizer_Q8 h) fun h ↦ by
      simpa [mul_assoc] using mul_mem (Tst_le_normalizer_Q8 h) hsN
  refine le_antisymm (fun u hu ↦ ?_) hON
  have mkC {x w : UQ} (hw : w ∈ Ost) (h : w * x * w⁻¹ = unitI ∨ w * x * w⁻¹ = -unitI) :
      ∃ w₁ ∈ Ost, w₁ * x * w₁⁻¹ = unitI := h.elim (fun h1 ↦ ⟨w, hw, h1⟩) fun h2 ↦
    ⟨unitJ * w, mul_mem (hQ_O (unitJ_mem_binaryDihedralUnitarySubgroup 2)) hw, by
      rw [show (unitJ * w) * x * (unitJ * w)⁻¹ = unitJ * (w * x * w⁻¹) * unitJ⁻¹ by group, h2]
      exact Subtype.ext (by rw [unitary_conj_val]; ext <;> simp [Unitary.coe_neg])⟩
  have cne (w : UQ) : w * unitI * w⁻¹ ≠ 1 ∧ w * unitI * w⁻¹ ≠ -1 := by
    have hre : ((w * unitI * w⁻¹ : UQ) : ℍ[ℝ]).re = 0 := by rw [re_conj_unitary]; simp
    exact ⟨fun h ↦ by rw [h] at hre; simp at hre,
      fun h ↦ by rw [h] at hre; simp [Unitary.coe_neg] at hre⟩
  obtain ⟨sJ, hsJO, hcJ⟩ : ∃ sJ ∈ Ost, sJ * unitJ * sJ⁻¹ = unitI := by
    obtain ⟨t₀, ht₀⟩ := binaryTetrahedralCubicHom_surjective (Multiplicative.ofAdd 1)
    have hnq : t₀.val ∉ Q8 := fun hm ↦ by
      have hker : t₀ ∈ binaryTetrahedralCubicHom.ker :=
        ker_binaryTetrahedralCubicHom.symm ▸ Subgroup.mem_subgroupOf.mpr hm
      have h1 : binaryTetrahedralCubicHom t₀ = 1 := MonoidHom.mem_ker.mp hker
      rw [ht₀] at h1
      exact (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective h1)
    have hnc (v : UQ) (hvT : v ∈ Tst) (hc : v * unitI * v⁻¹ = unitI) : v ∈ Q8 :=
      (mem_Q8_or_mul_inv_octG_of_comm_unitI (Tst_le_normalizer_Q8 hvT) hc).resolve_right fun hcos ↦
        octahedralGen_notMem_binaryTetrahedralSubgroup <| by
          rw [show octahedralGen = (v * octG⁻¹)⁻¹ * v by change octG = _; group]
          exact mul_mem (inv_mem (hQ_T hcos)) hvT
    have ht₀O := binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup t₀.property
    have hO2 := mul_mem (inv_mem ht₀O) octahedralGen_mem_binaryOctahedralSubgroup
    rcases mem_Q8_cases ((Subgroup.mem_normalizer_iff.mp
        (Tst_le_normalizer_Q8 t₀.property) unitI).mp unitI_mem_Q8) with
      h | h | h | h | h | h | h | h
    · exact absurd h (cne t₀.val).1
    · exact absurd h (cne t₀.val).2
    · exact absurd (hnc t₀.val t₀.property h) hnq
    · exfalso; have hJt := hnc (unitJ * t₀.val)
        (mul_mem (hQ_T (unitJ_mem_binaryDihedralUnitarySubgroup 2)) t₀.property) (by
          rw [show (unitJ * t₀.val) * unitI * (unitJ * t₀.val)⁻¹ =
            unitJ * (t₀.val * unitI * t₀.val⁻¹) * unitJ⁻¹ by group, h]
          exact Subtype.ext (by rw [unitary_conj_val]; ext <;> simp [Unitary.coe_neg]))
      exact hnq ((show t₀.val = unitJ⁻¹ * (unitJ * t₀.val) by group) ▸
        mul_mem (inv_mem (unitJ_mem_binaryDihedralUnitarySubgroup 2)) hJt)
    · exact mkC (inv_mem ht₀O) (.inl (by rw [← h]; group))
    · exact mkC (inv_mem ht₀O) (.inr (by
        rw [show unitJ = -(t₀.val * unitI * t₀.val⁻¹) by rw [h, neg_neg], conj_neg_unitary]
        simp [mul_assoc]))
    · exact mkC hO2 (.inl (by rw [show (t₀.val⁻¹ * octG) * unitJ * (t₀.val⁻¹ * octG)⁻¹ =
        t₀.val⁻¹ * (octG * unitJ * octG⁻¹) * (t₀.val⁻¹)⁻¹ by group, hoct.2, ← h]; group))
    · exact mkC hO2 (.inr (by
        rw [show (t₀.val⁻¹ * octG) * unitJ * (t₀.val⁻¹ * octG)⁻¹ =
          t₀.val⁻¹ * (octG * unitJ * octG⁻¹) * (t₀.val⁻¹)⁻¹ by group, hoct.2,
          show unitK = -(t₀.val * unitI * t₀.val⁻¹) by rw [h, neg_neg], conj_neg_unitary]
        simp [mul_assoc]))
  obtain ⟨w, hw, hwI⟩ : ∃ w ∈ Ost, w * (u * unitI * u⁻¹) * w⁻¹ = unitI := by
    have hsKi : sJ * octG⁻¹ * unitK * (sJ * octG⁻¹)⁻¹ = unitI := by
      rw [show (sJ * octG⁻¹) * unitK * (sJ * octG⁻¹)⁻¹ =
        sJ * (octG⁻¹ * unitK * octG) * sJ⁻¹ by group,
        show octG⁻¹ * unitK * octG = unitJ by rw [← hoct.2]; group, hcJ]
    have hsK := mul_mem hsJO (inv_mem octahedralGen_mem_binaryOctahedralSubgroup)
    rcases mem_Q8_cases ((Subgroup.mem_normalizer_iff.mp hu unitI).mp unitI_mem_Q8) with
      h | h | h | h | h | h | h | h
    exacts [absurd h (cne u).1, absurd h (cne u).2,
      mkC (one_mem _) (.inl (by simpa using h)), mkC (one_mem _) (.inr (by simpa using h)),
      mkC hsJO (.inl (h ▸ hcJ)), mkC hsJO (.inr (by rw [h, conj_neg_unitary, hcJ])),
      mkC hsK (.inl (h ▸ hsKi)), mkC hsK (.inr (by rw [h, conj_neg_unitary, hsKi]))]
  rcases mem_Q8_or_mul_inv_octG_of_comm_unitI (mul_mem (hON hw) hu)
      (by simpa [mul_assoc] using hwI) with h1 | h2
  exacts [(show u = w⁻¹ * (w * u) by group) ▸ mul_mem (inv_mem hw) (hQ_O h1),
    (show u = w⁻¹ * (w * u) by group) ▸ mul_mem (inv_mem hw)
      (mem_binaryOctahedralSubgroup_iff.mpr (.inr (hQ_T h2)))]

/-! ### 4. Double Cover on `S²`, Pole Stabilizers, and Subgroup Rigidity -/
section SphereDoubleCover
private abbrev S2 := {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}

/-- Antipodal map `v ↦ -v` on the unit sphere `{v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}`. -/
def unitSphereAntipode (p : {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}) :
    {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1} := ⟨-p.val, by simp [p.property]⟩

@[simp] theorem unitSphereAntipode_involutive
    (p : {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}) :
    unitSphereAntipode (unitSphereAntipode p) = p := Subtype.ext (neg_neg _)

theorem unitSphereAntipode_ne (p : {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}) :
    p ≠ unitSphereAntipode p := fun h ↦ by
  have h0 : p.val = 0 := (smul_eq_zero.mp (show (2 : ℝ) • p.val = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (congrArg Subtype.val h))).resolve_left
    two_ne_zero
  have := p.property; rw [h0, norm_zero] at this; norm_num at this

/-- Base pole `e₁ = (1, 0, 0)` on `{v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}`. -/
noncomputable def unitSphereBasePole : {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1} :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3))]⟩

/-- Double-cover action `unitary ℍ[ℝ] →* Equiv.Perm {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}`
via `Quaternion.rotateVec`. -/
noncomputable def unitSphereRotHom :
    unitary ℍ[ℝ] →* Equiv.Perm {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1} where
  toFun q :=
    { toFun := fun p ↦
        ⟨rotateVec (q : ℍ[ℝ]) p.val, by rw [norm_rotateVec (unitary_normSq q), p.property]⟩
      invFun := fun p ↦
        ⟨rotateVec ((q⁻¹ : UQ) : ℍ[ℝ]) p.val,
          by rw [norm_rotateVec (unitary_normSq q⁻¹), p.property]⟩
      left_inv := fun p ↦ Subtype.ext (by
        dsimp; rw [← rotateVec_mul, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one,
          rotateVec_one])
      right_inv := fun p ↦ Subtype.ext (by
        dsimp; rw [← rotateVec_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one,
          rotateVec_one]) }
  map_one' := by ext p : 1; exact Subtype.ext (rotateVec_one p.val)
  map_mul' _ _ := by ext p : 1; exact Subtype.ext (rotateVec_mul _ _ _)

private noncomputable abbrev rotSp := unitSphereRotHom

private noncomputable abbrev rotH (Γ : Subgroup UQ) := Γ.map unitSphereRotHom

private abbrev conjG (Γ : Subgroup UQ) (u : UQ) := Γ.map (MulAut.conj u).toMonoidHom

private abbrev anti := unitSphereAntipode

private noncomputable abbrev poleI := unitSphereBasePole

private lemma coe_poleI : (poleI : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![1, 0, 0] := rfl

@[simp] theorem unitSphereRotHom_antipode (q : unitary ℍ[ℝ])
    (p : {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}) :
    unitSphereRotHom q (unitSphereAntipode p) = unitSphereAntipode (unitSphereRotHom q p) :=
  Subtype.ext (by
    change rotateVec (q : ℍ[ℝ]) (-p.val) = -rotateVec (q : ℍ[ℝ]) p.val
    rw [show -p.val = (-1 : ℝ) • p.val by simp, rotateVec_smul, neg_one_smul])

theorem mem_ker_unitSphereRotHom {q : unitary ℍ[ℝ]} :
    q ∈ unitSphereRotHom.ker ↔ q = 1 ∨ q = -1 := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]; refine ⟨fun hid ↦ ?_, ?_⟩
  · refine ((rotateVec_eq_id_iff_of_normSq_one (unitary_normSq q)).mp fun v ↦ ?_).imp
      Subtype.ext fun h ↦ Subtype.ext (by simpa [Unitary.coe_neg] using h)
    by_cases hv : v = 0
    · subst hv; simpa using rotateVec_smul (q : ℍ[ℝ]) (0 : ℝ) 0
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hp := congrArg Subtype.val (hid ⟨‖v‖⁻¹ • v, by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]⟩)
      change rotateVec (q : ℍ[ℝ]) (‖v‖⁻¹ • v) = ‖v‖⁻¹ • v at hp
      have hv1 : ‖v‖ • (‖v‖⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      calc rotateVec (q : ℍ[ℝ]) v = rotateVec (q : ℍ[ℝ]) (‖v‖ • (‖v‖⁻¹ • v)) := by rw [hv1]
        _ = ‖v‖ • rotateVec (q : ℍ[ℝ]) (‖v‖⁻¹ • v) := rotateVec_smul _ _ _
        _ = v := by rw [hp, hv1]
  · rintro (rfl | rfl) p; · simp
    · exact Subtype.ext (by
        change rotateVec ((-1 : UQ) : ℍ[ℝ]) p.val = p.val
        rw [Unitary.coe_neg, OneMemClass.coe_one, rotateVec_neg, rotateVec_one])

private lemma sq_eq_one_UQ {q : UQ} : q ^ 2 = 1 ↔ q = 1 ∨ q = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> ext <;> simp [sq]⟩
  have hf : ((q : ℍ[ℝ]) - 1) * ((q : ℍ[ℝ]) + 1) = 0 := by
    rw [show ((q : ℍ[ℝ]) - 1) * ((q : ℍ[ℝ]) + 1) = (q : ℍ[ℝ]) ^ 2 - 1 by noncomm_ring,
      show (q : ℍ[ℝ]) ^ 2 = 1 by simpa [sq] using congrArg Subtype.val h, sub_self]
  exact (mul_eq_zero.mp hf).imp (fun h1 ↦ Subtype.ext (sub_eq_zero.mp h1)) fun h2 ↦
    Subtype.ext (by rw [Unitary.coe_neg, OneMemClass.coe_one]; exact eq_neg_of_add_eq_zero_left h2)

private lemma neg_one_ne_one : (-1 : UQ) ≠ 1 := fun h ↦ by
  have := congrArg (fun u : UQ ↦ (u : ℍ[ℝ]).re) h; simp [Unitary.coe_neg] at this; norm_num at this

/-- For a finite subgroup `Γ ≤ unitary ℍ[ℝ]`, `-1 ∈ Γ` iff `Nat.card Γ` is even. -/
theorem neg_one_mem_iff_even_natCard (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ] :
    (-1 : unitary ℍ[ℝ]) ∈ Γ ↔ Even (Nat.card Γ) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun h ↦ even_iff_two_dvd.mpr ((orderOf_eq_prime (p := 2) (x := (⟨-1, h⟩ : Γ))
    (Subtype.ext (by ext <;> simp [sq])) fun h1 ↦ neg_one_ne_one
      (congrArg Subtype.val h1)) ▸ orderOf_dvd_natCard _), fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp h)
  have hx1 : x ≠ 1 := fun h1 ↦ by subst h1; simp at hx
  exact ((sq_eq_one_UQ.mp (congrArg Subtype.val (hx ▸ pow_orderOf_eq_one x))).resolve_left
    fun h1 ↦ hx1 (Subtype.ext h1)) ▸ x.property

/-- Whenever `-1 ∈ K ≤ unitary ℍ[ℝ]` is finite,
`Nat.card K = 2 * Nat.card (K.map unitSphereRotHom)`. -/
theorem natCard_eq_two_mul_natCard_map_unitSphereRotHom {K : Subgroup (unitary ℍ[ℝ])}
    (hm1 : (-1 : unitary ℍ[ℝ]) ∈ K) :
    Nat.card K = 2 * Nat.card (K.map unitSphereRotHom) := by
  classical
  let f := rotSp.subgroupMap K
  have hker : Nat.card f.ker = 2 := by
    refine (Nat.card_congr (Equiv.mk (fun x ↦ decide (x.val.val = 1))
      (fun b ↦ if b then 1 else ⟨⟨-1, hm1⟩, MonoidHom.mem_ker.mpr (Subtype.ext
        (MonoidHom.mem_ker.mp (mem_ker_unitSphereRotHom.mpr (.inr rfl))))⟩)
      (fun x ↦ ?_) (fun b ↦ by cases b <;> simp [neg_one_ne_one]))).trans (by simp)
    rcases mem_ker_unitSphereRotHom.mp
        (MonoidHom.mem_ker.mp (congrArg Subtype.val x.property)) with h | h
    · dsimp only; rw [decide_eq_true h]; exact Subtype.ext (Subtype.ext h.symm)
    · have hne : x.val.val ≠ 1 := fun h1 ↦ neg_one_ne_one (h.symm.trans h1)
      dsimp only; rw [decide_eq_false hne]; exact Subtype.ext (Subtype.ext h.symm)
  have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
    (rotSp.subgroupMap_surjective K)).toEquiv, hker] at hq
  linarith

/-- If `Nat.card (Γ.map unitSphereRotHom)` is even, then `-1 ∈ Γ`. -/
theorem neg_one_mem_of_even_natCard_map_unitSphereRotHom {Γ : Subgroup (unitary ℍ[ℝ])} [Finite Γ]
    (he : Even (Nat.card (Γ.map unitSphereRotHom))) : (-1 : unitary ℍ[ℝ]) ∈ Γ := by
  by_contra hnm1
  have hinj : Function.Injective (rotSp.subgroupMap Γ) :=
    (injective_iff_map_eq_one _).mpr fun x hx ↦
      (mem_ker_unitSphereRotHom.mp (MonoidHom.mem_ker.mpr (congrArg Subtype.val hx))).elim
        (fun h1 ↦ Subtype.ext h1) fun h2 ↦ absurd (h2 ▸ x.property) hnm1
  exact hnm1 ((neg_one_mem_iff_even_natCard Γ).mpr ((Nat.card_congr
    (Equiv.ofBijective _ ⟨hinj, rotSp.subgroupMap_surjective Γ⟩)).symm ▸ he))

private lemma conj_poleI (p : S2) : ∃ u : UQ, rotSp u p = poleI := by
  by_cases ha : ⟪p.val, poleI.val⟫ = -1
  · have hp : p = anti poleI := Subtype.ext (by
      change p.val = -poleI.val; rw [← sub_eq_zero, sub_neg_eq_add, ← norm_eq_zero]
      have : ‖p.val + poleI.val‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, p.property, poleI.property, ha]; ring
      nlinarith [norm_nonneg (p.val + poleI.val)])
    refine ⟨unitJ, hp ▸ Subtype.ext ?_⟩; change rotateVec (unitJ : ℍ[ℝ]) (-poleI.val) = poleI.val
    rw [rotateVec_def, coe_unitJ, ofVec_def]; ext i
    fin_cases i <;> simp [coe_poleI, vecPart_def, mkVec_def]
  · exact ⟨⟨arcQuat p.val poleI.val, (mem_unitary_iff_normSq_eq_one _).mpr
        (normSq_arcQuat p.property poleI.property ha)⟩,
      Subtype.ext (rotateVec_arcQuat p.property poleI.property ha)⟩

private lemma qconj_eq_iff {q : UQ} (x y : ℍ[ℝ]) :
    (q : ℍ[ℝ]) * x * star (q : ℍ[ℝ]) = y ↔ (q : ℍ[ℝ]) * x = y * (q : ℍ[ℝ]) :=
  ⟨fun h ↦ by rw [← h, mul_assoc, mul_assoc, star_mul_self, unitary_normSq q, coe_one, mul_one],
   fun h ↦ by rw [h, mul_assoc, self_mul_star, unitary_normSq q, coe_one, mul_one]⟩

private lemma rotSp_poleI_iff {q : UQ} :
    (rotSp q poleI = poleI ↔ (q : ℍ[ℝ]).imJ = 0 ∧ (q : ℍ[ℝ]).imK = 0) ∧
    (rotSp q poleI = anti poleI ↔ (q : ℍ[ℝ]).re = 0 ∧ (q : ℍ[ℝ]).imI = 0) := by
  have hofI : ofVec poleI.val = (unitI : ℍ[ℝ]) := by ext <;> simp [ofVec_def, mkVec_def, coe_poleI]
  refine ⟨?_, ?_⟩
  · rw [Subtype.ext_iff]; change rotateVec (q : ℍ[ℝ]) poleI.val = poleI.val ↔ _
    rw [← ofVec_inj, ofVec_rotateVec, hofI, qconj_eq_iff]
    exact ⟨fun h ↦ ⟨by have := congrArg QuaternionAlgebra.imK h; simp at this; linarith,
      by have := congrArg QuaternionAlgebra.imJ h; simp at this; linarith⟩,
      fun ⟨hj, hk⟩ ↦ by ext <;> simp [hj, hk]⟩
  · rw [Subtype.ext_iff]; change rotateVec (q : ℍ[ℝ]) poleI.val = (anti poleI).val ↔ _
    rw [← ofVec_inj, ofVec_rotateVec, hofI, show ofVec (anti poleI).val = -(unitI : ℍ[ℝ]) by
        change ofVec (-poleI.val) = _; rw [show -poleI.val = (-1 : ℝ) • poleI.val by simp,
          ofVec_smul, hofI, neg_one_smul], qconj_eq_iff]
    exact ⟨fun h ↦ ⟨by have := congrArg QuaternionAlgebra.imI h; simp at this; linarith,
      by have := congrArg QuaternionAlgebra.re h; simp at this; linarith⟩,
      fun ⟨hr, hi⟩ ↦ by ext <;> simp [hr, hi]⟩

/-- Every non-central unit quaternion `q ≠ ±1` fixes an antipodal pair of poles `{N, -N}` on `S²`
and no other points of `S²`. -/
theorem exists_fixed_poles_unitSphereRotHom {q : unitary ℍ[ℝ]} (hq1 : q ≠ 1) (hq2 : q ≠ -1) :
    ∃ N : {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1},
      ∀ p : {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1},
        unitSphereRotHom q p = p ↔ p = N ∨ p = unitSphereAntipode N := by
  have hns := unitary_normSq q; set r := (q : ℍ[ℝ]).re; set v := (q : ℍ[ℝ]).vecPart
  have hrv : r ^ 2 + ‖v‖ ^ 2 = 1 := by rw [← normSq_mkVec r v, mkVec_re_vecPart, hns]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, norm_zero, zero_pow two_ne_zero, add_zero] at hrv
    rcases sq_eq_one_iff.mp hrv with h | h
    · exact hq1 (Subtype.ext (by rw [← mkVec_re_vecPart (q : ℍ[ℝ]), show (q : ℍ[ℝ]).re = 1 from h,
        show (q : ℍ[ℝ]).vecPart = 0 from hv0]; ext <;> simp [mkVec_def]))
    · exact hq2 (Subtype.ext (by
        rw [← mkVec_re_vecPart (q : ℍ[ℝ]), Unitary.coe_neg, OneMemClass.coe_one,
          show (q : ℍ[ℝ]).re = -1 from h, show (q : ℍ[ℝ]).vecPart = 0 from hv0]
        ext <;> simp [mkVec_def]))
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let N : S2 := ⟨‖v‖⁻¹ • v, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']⟩
  obtain ⟨u, hu⟩ := conj_poleI N
  have hNf : rotSp q N = N := Subtype.ext (by
    change rotateVec (q : ℍ[ℝ]) N.val = N.val; rw [← ofVec_inj, ofVec_rotateVec,
      show ofVec N.val = ‖v‖⁻¹ • ofVec v from ofVec_smul ‖v‖⁻¹ v, mul_smul_comm, smul_mul_assoc,
      show (q : ℍ[ℝ]) * ofVec v = ofVec v * (q : ℍ[ℝ]) by
        rw [← mkVec_re_vecPart (q : ℍ[ℝ]), ofVec_def, mkVec_mul_mkVec, mkVec_mul_mkVec]
        dsimp only [v]; simp,
      mul_assoc, self_mul_star, hns]; simp)
  set w := u * q * u⁻¹
  have hwf : rotSp w poleI = poleI := by
    dsimp [w]; rw [← hu, map_mul, map_mul, map_inv]; simp [Equiv.Perm.mul_apply, hNf]
  obtain ⟨hj0, hk0⟩ := rotSp_poleI_iff.1.mp hwf
  have hbi : (w : ℍ[ℝ]).imI ≠ 0 := fun hi0 ↦ by
    have hns' := unitary_normSq w; rw [normSq_def', hi0, hj0, hk0] at hns'
    rcases sq_eq_one_iff.mp (by linarith : (w : ℍ[ℝ]).re ^ 2 = 1) with h | h
    · exact hq1 ((MulEquiv.map_eq_one_iff (MulAut.conj u)).mp
        (by ext <;> simp [h, hi0, hj0, hk0] : w = 1))
    · exact hq2 ((MulAut.conj u).injective (by simpa [MulAut.conj_apply, conj_neg_unitary] using
        (by ext <;> simp [h, hi0, hj0, hk0, Unitary.coe_neg] : w = -1)))
  refine ⟨N, fun p ↦ ?_⟩; let p' := rotSp u p
  have hau : anti poleI = rotSp u (anti N) := by
    rw [← hu]; exact (unitSphereRotHom_antipode u N).symm
  have hpi : (p = N ∨ p = anti N) ↔ (p' = poleI ∨ p' = anti poleI) := by
    rw [hau, ← hu]; simp only [p', EquivLike.apply_eq_iff_eq]
  have hri : rotSp q p = p ↔ rotSp w p' = p' := by
    dsimp only [p', w]; rw [map_mul, map_mul, map_inv]
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      EquivLike.apply_eq_iff_eq]
  rw [hri, hpi, Subtype.ext_iff]; change rotateVec (w : ℍ[ℝ]) p'.val = p'.val ↔ _
  rw [← ofVec_inj, ofVec_rotateVec, qconj_eq_iff]
  refine ⟨fun hcm ↦ ?_, fun hp' ↦ by rcases hp' with h | h <;> rw [h] <;> ext <;>
    simp [ofVec_def, mkVec_def, coe_poleI, anti, unitSphereAntipode, hj0, hk0]⟩
  have hk := congrArg QuaternionAlgebra.imK hcm; have hj := congrArg QuaternionAlgebra.imJ hcm
  simp only [ofVec_def, mkVec_def, Quaternion.imK_mul, Quaternion.imJ_mul, hj0, hk0] at hk hj
  have hp1 : p'.val 1 = 0 :=
    (mul_eq_zero.mp (by linarith : (w : ℍ[ℝ]).imI * p'.val 1 = 0)).resolve_left hbi
  have hp2 : p'.val 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (w : ℍ[ℝ]).imI * p'.val 2 = 0)).resolve_left hbi
  have hsq : ‖p'.val‖ ^ 2 = 1 := by rw [p'.property]; norm_num
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three] at hsq
  rcases (show p'.val 0 = 1 ∨ p'.val 0 = -1 by simpa [hp1, hp2] using hsq) with hp0 | hp0
  · exact .inl (Subtype.ext (by ext i; fin_cases i <;> simp [coe_poleI, hp0, hp1, hp2]))
  · exact .inr (Subtype.ext (by ext i; fin_cases i <;>
      simp [unitSphereAntipode, coe_poleI, hp0, hp1, hp2]))

/-- A finite subgroup of `unitary ℍ[ℝ]` fixing a pole on `S²` is conjugate to
`cyclicUnitarySubgroup (Nat.card Γ)`. -/
theorem exists_conj_cyclicUnitarySubgroup_of_fixed_pole
    (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ]
    (p : {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1})
    (hf : ∀ g ∈ Γ, unitSphereRotHom g p = p) :
    ∃ u : unitary ℍ[ℝ], Γ.map (MulAut.conj u).toMonoidHom = cyclicUnitarySubgroup (Nat.card Γ) := by
  obtain ⟨u, hu⟩ := conj_poleI p
  have _ := Finite.of_surjective _ ((MulAut.conj u).toMonoidHom.subgroupMap_surjective Γ)
  refine ⟨u, (card_map_conj Γ u) ▸ eq_cyclicUnitarySubgroup_of_imJ_eq_zero_of_imK_eq_zero _ ?_⟩
  rintro _ ⟨g, hg, rfl⟩; rw [← rotSp_poleI_iff.1]
  change rotSp (u * g * u⁻¹) poleI = poleI; rw [← hu, map_mul, map_mul, map_inv]
  simp [Equiv.Perm.mul_apply, hf g hg]

private lemma two_mul_card_ker_of_surj {A : Type*} [Group A]
    (f : A →* Multiplicative (ZMod 2)) (hf : Function.Surjective f) :
    2 * Nat.card f.ker = Nat.card A := by
  have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2)), Fintype.card_multiplicative,
    ZMod.card] at hq
  exact hq.symm

/-- A finite subgroup of `unitary ℍ[ℝ]` of cardinality `4 * q` (`q ≠ 0`) preserving and flipping
an antipodal pole pair `{p, -p}` is conjugate to `binaryDihedralUnitarySubgroup q`. -/
theorem exists_conj_binaryDihedralUnitarySubgroup_of_antipodal_orbit
    (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ] {q : ℕ} [NeZero q]
    (hcard : Nat.card Γ = 4 * q) (p : {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1})
    (hp : ∀ g ∈ Γ, unitSphereRotHom g p = p ∨ unitSphereRotHom g p = unitSphereAntipode p)
    (hfl : ∃ g ∈ Γ, unitSphereRotHom g p = unitSphereAntipode p) :
    ∃ u : unitary ℍ[ℝ], Γ.map (MulAut.conj u).toMonoidHom = binaryDihedralUnitarySubgroup q := by
  classical
  obtain ⟨u₁, hu₁⟩ := conj_poleI p; obtain ⟨g₀, hg₀, hfl₀⟩ := hfl
  have hs₁ : rotSp (u₁ * g₀ * u₁⁻¹) poleI = anti poleI := by
    rw [← hu₁, map_mul, map_mul, map_inv]
    simp [Equiv.Perm.mul_apply, hfl₀, unitSphereRotHom_antipode]
  obtain ⟨hr, hi⟩ := rotSp_poleI_iff.2.mp hs₁; set s := u₁ * g₀ * u₁⁻¹
  obtain ⟨u₂, hu₂i, hu₂s⟩ : ∃ u₂ : UQ, ((u₂ : ℍ[ℝ]).imJ = 0 ∧ (u₂ : ℍ[ℝ]).imK = 0) ∧
      u₂ * s * u₂⁻¹ = unitJ := by
    have hns := unitary_normSq s; rw [normSq_def', hr, hi] at hns
    let w : UQ := ⟨⟨(s : ℍ[ℝ]).imJ, -(s : ℍ[ℝ]).imK, 0, 0⟩,
      (mem_unitary_iff_normSq_eq_one _).mpr (by simp only [normSq_def']; linarith)⟩
    obtain ⟨θ, hθ⟩ := exists_torusExp_of_imJ_imK (q := w) rfl rfl
    let u₂ := toSU.symm (torE (θ / 2))
    have hut : toSU u₂ = torE (θ / 2) := toSU.apply_symm_apply _
    have hu_ic : (u₂ : ℍ[ℝ]).imJ = 0 ∧ (u₂ : ℍ[ℝ]).imK = 0 := by
      have hm := congrArg (fun g : TauCeti.SU2 ↦ (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hut
      rw [coe_unitaryEquivSpecialUnitaryGroup_apply, TauCeti.SU2.coe_torusExp,
        toComplexMatrix_apply] at hm
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply,
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte] at hm
      exact ⟨by simpa using congrArg Complex.re hm, by simpa using congrArg Complex.im hm⟩
    have hus : u₂ * u₂ = w := toSU.injective (by
      rw [map_mul, hut, ← TauCeti.SU2.torusExp_add, add_halves]; exact hθ.symm)
    have hst1 : (u₂ : ℍ[ℝ]) * star (u₂ : ℍ[ℝ]) = 1 := by simp
    have hst2 : star (u₂ : ℍ[ℝ]) * (u₂ : ℍ[ℝ]) = 1 := by simp
    refine ⟨u₂, hu_ic, Subtype.ext ?_⟩; rw [unitary_conj_val,
      show (s : ℍ[ℝ]) = (unitJ : ℍ[ℝ]) * (w : ℍ[ℝ]) by ext <;> simp [w, hr, hi], ← hus]
    calc (u₂ : ℍ[ℝ]) * ((unitJ : ℍ[ℝ]) * ((u₂ * u₂ : UQ) : ℍ[ℝ])) * star (u₂ : ℍ[ℝ])
        = ((unitJ : ℍ[ℝ]) * star (u₂ : ℍ[ℝ])) * ((u₂ : ℍ[ℝ]) * u₂) * star (u₂ : ℍ[ℝ]) := by
          rw [Submonoid.coe_mul, ← mul_assoc, show (u₂ : ℍ[ℝ]) * unitJ = unitJ * star (u₂ : ℍ[ℝ])
            by ext <;> simp [hu_ic.1, hu_ic.2], mul_assoc, mul_assoc]
      _ = (unitJ : ℍ[ℝ]) * ((star (u₂ : ℍ[ℝ]) * u₂) * ((u₂ : ℍ[ℝ]) * star (u₂ : ℍ[ℝ]))) := by
          simp only [mul_assoc]
      _ = (unitJ : ℍ[ℝ]) := by rw [hst2, hst1, mul_one, mul_one]
  let u := u₂ * u₁; let Γ₂ := conjG Γ u
  have _ := Finite.of_surjective _ ((MulAut.conj u).toMonoidHom.subgroupMap_surjective Γ)
  have hc2 : Nat.card Γ₂ = 4 * q := hcard ▸ card_map_conj Γ u
  have hup : rotSp u p = poleI := by
    dsimp [u]; rw [map_mul, Equiv.Perm.mul_apply, hu₁]; exact rotSp_poleI_iff.1.mpr hu₂i
  have hp2 : ∀ x : Γ₂, rotSp x.val poleI = poleI ∨ rotSp x.val poleI = anti poleI := by
    rintro ⟨_, g, hg, rfl⟩; change rotSp (u * g * u⁻¹) poleI = _ ∨ _
    rw [← hup, map_mul, map_mul, map_inv]; exact (hp g hg).imp
      (fun h1 ↦ by simp [Equiv.Perm.mul_apply, h1])
      fun h2 ↦ by simp [Equiv.Perm.mul_apply, h2, unitSphereRotHom_antipode]
  have hJ2 : unitJ ∈ Γ₂ := ⟨g₀, hg₀, by dsimp [u, s] at hu₂s ⊢; rw [← hu₂s]; group⟩
  let sh : Γ₂ →* Multiplicative (ZMod 2) :=
    { toFun := fun g ↦
        if rotSp g.val poleI = poleI then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hne := unitSphereAntipode_ne poleI
        rcases hp2 x with hx | hx <;> rcases hp2 y with hy | hy
        · simp only [map_mul, Equiv.Perm.mul_apply, Subgroup.coe_mul, hx, hy, ↓reduceIte]; rfl
        · simp only [map_mul, Equiv.Perm.mul_apply, Subgroup.coe_mul, unitSphereRotHom_antipode,
            hx, hy, hne.symm, ↓reduceIte]; rfl
        · simp only [map_mul, Equiv.Perm.mul_apply, Subgroup.coe_mul, hx, hy, hne.symm,
            ↓reduceIte]; rfl
        · simp only [map_mul, Equiv.Perm.mul_apply, Subgroup.coe_mul, hx, hy,
            unitSphereRotHom_antipode, unitSphereAntipode_involutive, hne.symm, ↓reduceIte]
          change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
          rw [← ofAdd_add]; rfl }
  have hss : Function.Surjective sh := fun z ↦ by
    rcases Multiplicative.ofAdd.surjective z with ⟨a, rfl⟩; fin_cases a
    · exact ⟨1, by rw [map_one]; rfl⟩
    · exact ⟨⟨unitJ, hJ2⟩, ite_eq_right_iff.mpr fun h ↦ absurd (h.symm.trans
        (rotSp_poleI_iff (q := unitJ) |>.2.mpr ⟨by simp, by simp⟩)) (unitSphereAntipode_ne _)⟩
  let K₀ := sh.ker.map Γ₂.subtype
  have _ := Finite.of_equiv sh.ker (Subgroup.equivMapOfInjective _ _ Γ₂.subtype_injective).toEquiv
  have hK₀c : Nat.card K₀ = 2 * q := by
    have h2 := two_mul_card_ker_of_surj sh hss
    have heq := Nat.card_congr
      (Subgroup.equivMapOfInjective sh.ker Γ₂.subtype Γ₂.subtype_injective).toEquiv
    change Nat.card sh.ker = Nat.card K₀ at heq; rw [hc2, heq] at h2; omega
  have hK₀e : K₀ = cycU (2 * q) :=
    hK₀c ▸ eq_cyclicUnitarySubgroup_of_imJ_eq_zero_of_imK_eq_zero K₀ fun _ ⟨x, hx, hxq⟩ ↦ by
      rw [← hxq, ← rotSp_poleI_iff.1]; change sh x = 1 at hx; dsimp [sh] at hx
      split_ifs at hx with h; · exact h
      · exact absurd (Multiplicative.ofAdd.injective hx) (by decide)
  have hrm : rot2 q ∈ Γ₂ := by
    have hpi : Real.pi / (q : ℝ) = 2 * Real.pi / ((2 * q : ℕ) : ℝ) := by push_cast; ring
    have hrot_eq : rot2 q = cycG (2 * q) := by ext <;> simp [hpi]
    have : rot2 q ∈ K₀ := hK₀e.symm ▸ hrot_eq ▸ cyclicUnitaryGenerator_mem (2 * q)
    rcases this with ⟨x, _, hx⟩; exact hx ▸ x.property
  refine ⟨u, (Subgroup.eq_of_le_of_card_ge ?_ (by
    rw [hc2, natCard_binaryDihedralUnitarySubgroup q])).symm⟩
  rw [binaryDihedralUnitarySubgroup_eq_closure q, Subgroup.closure_le, Set.insert_subset_iff,
    Set.singleton_subset_iff]; exact ⟨hrm, hJ2⟩

private lemma comm_of_sq {G : Type*} [Group G] (hs : ∀ x : G, x ^ 2 = 1) (a b : G) :
    a * b = b * a := by
  have hi (x : G) : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hs x)
  rw [← hi (a * b), mul_inv_rev, hi a, hi b]

/-- Every finite subgroup of `unitary ℍ[ℝ]` of order `8` with exponent dividing `4` is conjugate
to `binaryDihedralUnitarySubgroup 2` (`Q₈`). -/
theorem exists_conj_Q8_of_card_eight (K : Subgroup (unitary ℍ[ℝ])) [Finite K]
    (hc : Nat.card K = 8) (hp : ∀ u ∈ K, u ^ 4 = 1) :
    ∃ v : unitary ℍ[ℝ], K.map (MulAut.conj v).toMonoidHom = binaryDihedralUnitarySubgroup 2 := by
  classical
  have hsq : ∀ h : rotH K, h ^ 2 = 1 := fun ⟨_, u, hu, rfl⟩ ↦ Subtype.ext (by
    change rotSp u ^ 2 = 1; rw [← map_pow]; exact MonoidHom.mem_ker.mp
      (mem_ker_unitSphereRotHom.mpr (sq_eq_one_UQ.mp (by rw [← pow_mul]; exact hp u hu))))
  have hm1 : (-1 : UQ) ∈ K := (neg_one_mem_iff_even_natCard K).mpr (by rw [hc]; exact ⟨4, rfl⟩)
  have hKc : Nat.card (rotH K) = 4 := by
    have := natCard_eq_two_mul_natCard_map_unitSphereRotHom hm1
    change Nat.card K = 2 * Nat.card (rotH K) at this; omega
  obtain ⟨u₁, hu₁, h1, hm⟩ : ∃ u₁ ∈ K, u₁ ≠ 1 ∧ u₁ ≠ -1 := by
    by_contra hall; push Not at hall
    have hle : rotH K ≤ ⊥ := fun _ ⟨u, hu, he⟩ ↦ Subgroup.mem_bot.mpr (he ▸
      MonoidHom.mem_ker.mp (mem_ker_unitSphereRotHom.mpr
        (if h : u = 1 then .inl h else .inr (hall u hu h))))
    have h1' : Nat.card (rotH K) = 1 := by rw [le_bot_iff.mp hle]; exact Nat.card_unique
    omega
  obtain ⟨N, hN⟩ := exists_fixed_poles_unitSphereRotHom h1 hm
  have hpr (g) (hg : g ∈ K) : rotSp g N = N ∨ rotSp g N = anti N := by
    have := Equiv.Perm.congr_fun (congrArg Subtype.val
      (comm_of_sq hsq ⟨_, ⟨g, hg, rfl⟩⟩ ⟨_, ⟨u₁, hu₁, rfl⟩⟩)) N
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      (hN N).mpr (.inl rfl)] at this
    exact (hN (rotSp g N)).mp this.symm
  refine exists_conj_binaryDihedralUnitarySubgroup_of_antipodal_orbit K (q := 2) hc N hpr ?_
  by_contra hno; push Not at hno
  obtain ⟨v, hv⟩ := exists_conj_cyclicUnitarySubgroup_of_fixed_pole K N
    fun g hg ↦ (hpr g hg).resolve_right (hno g hg)
  rw [hc] at hv
  have hmem : cyclicUnitaryGenerator 8 ∈ K.map (MulAut.conj v).toMonoidHom :=
    hv ▸ cyclicUnitaryGenerator_mem 8
  obtain ⟨u, hu, he⟩ := hmem
  have := orderOf_cyclicUnitaryGenerator (by omega : 0 < 8) ▸
    orderOf_dvd_of_pow_eq_one (by rw [← he, ← map_pow, hp u hu, map_one])
  omega

/-- A subgroup `M ≤ binaryOctahedralSubgroup` of order `24` containing `Q₈` equals `T*`. -/
theorem eq_binaryTetrahedralSubgroup_of_card_twentyFour (M : Subgroup (unitary ℍ[ℝ]))
    (hQ : binaryDihedralUnitarySubgroup 2 ≤ M) (hO : M ≤ binaryOctahedralSubgroup)
    (hc : Nat.card M = 24) : M = binaryTetrahedralSubgroup := by
  let s : M →* Multiplicative (ZMod 2) := binaryOctahedralSignHom.comp (Subgroup.inclusion hO)
  by_cases ht : ∀ x : M, s x = 1
  · exact Subgroup.eq_of_le_of_card_ge (fun u hu ↦ Subgroup.mem_subgroupOf.mp
      (by rw [← ker_binaryOctahedralSignHom, MonoidHom.mem_ker]; exact ht ⟨u, hu⟩))
      (by rw [hc, natCard_binaryTetrahedralSubgroup])
  · exfalso; push Not at ht; obtain ⟨x₀, hx₀⟩ := ht
    have hsj : Function.Surjective s := fun z ↦ by
      rcases Multiplicative.ofAdd.surjective z with ⟨a, rfl⟩; fin_cases a
      · exact ⟨1, by rw [map_one]; rfl⟩
      · obtain ⟨c, hce⟩ := Multiplicative.ofAdd.surjective (s x₀)
        fin_cases c; exacts [absurd hce.symm hx₀, ⟨x₀, hce.symm⟩]
    have hkc : Nat.card s.ker = 12 := by
      have := two_mul_card_ker_of_surj s hsj; rw [hc] at this; omega
    have hQk : Q8.subgroupOf M ≤ s.ker := fun x hx ↦ MonoidHom.mem_ker.mpr
      (binaryOctahedralSignHom_apply_of_mem (q := ⟨x.val, hO x.property⟩)
        (binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup hx))
    have hQc : Nat.card (Q8.subgroupOf M) = 8 := by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ M.subtype_injective).toEquiv,
        Subgroup.map_subgroupOf_eq_of_le hQ, natCard_binaryDihedralUnitarySubgroup 2]
    have := hQc ▸ hkc ▸ Subgroup.card_dvd_of_le hQk; omega

/-- Lifting a subgroup `L ≤ Γ.map unitSphereRotHom` along `unitSphereRotHom` when `-1 ∈ Γ`. -/
theorem lift_unitSphereRotHom_props {Γ : Subgroup (unitary ℍ[ℝ])} [Finite Γ]
    (hm1 : (-1 : unitary ℍ[ℝ]) ∈ Γ) (L : Subgroup (Γ.map unitSphereRotHom)) :
    let H := Γ.map unitSphereRotHom
    let K := (L.map H.subtype).comap unitSphereRotHom
    K ≤ Γ ∧ (-1 : unitary ℍ[ℝ]) ∈ K ∧
      K.map unitSphereRotHom = L.map H.subtype ∧ Nat.card K = 2 * Nat.card L := by
  intro H K
  have hcm : H.comap rotSp = Γ := le_antisymm (fun u ⟨g, hg, hgu⟩ ↦
    (mem_ker_unitSphereRotHom (q := u * g⁻¹).mp (MonoidHom.mem_ker.mpr (by
      rw [map_mul, map_inv, hgu, mul_inv_cancel]))).elim
      (fun h1 ↦ (mul_inv_eq_one.mp h1).symm ▸ hg)
      fun h2 ↦ (show u = (-1 : UQ) * g by rw [← h2]; group) ▸ mul_mem hm1 hg)
    (Subgroup.le_comap_map _ _)
  have hKΓ : K ≤ Γ := fun u ⟨x, _, hx⟩ ↦ hcm ▸ (hx ▸ x.property : rotSp u ∈ H)
  have _ := Finite.of_injective (Subgroup.inclusion hKΓ) (Subgroup.inclusion_injective hKΓ)
  have hm1K : (-1 : UQ) ∈ K := ⟨1, one_mem L,
    (MonoidHom.mem_ker.mp (mem_ker_unitSphereRotHom.mpr (.inr rfl))).symm⟩
  have hKm : rotH K = L.map H.subtype := Subgroup.map_comap_eq_self fun _ ⟨x, _, hx⟩ ↦ by
    rcases x.property with ⟨g, _, hg⟩; exact ⟨g, hg.trans hx⟩
  have hKc : Nat.card K = 2 * Nat.card L := by
    change K.map rotSp = L.map H.subtype at hKm
    rw [natCard_eq_two_mul_natCard_map_unitSphereRotHom hm1K,
      show K.map unitSphereRotHom = L.map H.subtype from hKm,
      Nat.card_congr (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective).toEquiv.symm]
  exact ⟨hKΓ, hm1K, hKm, hKc⟩

/-- If `-1 ∈ Γ ≤ unitary ℍ[ℝ]` and `Γ.map unitSphereRotHom` has a normal subgroup `N` of order `4`
and exponent `2`, then `Γ` conjugates between `Q₈` and `binaryOctahedralSubgroup`. -/
theorem exists_conj_le_binaryOctahedral_of_normal_kleinFour (Γ : Subgroup (unitary ℍ[ℝ])) [Finite Γ]
    (hm1 : (-1 : unitary ℍ[ℝ]) ∈ Γ) (N : Subgroup (Γ.map unitSphereRotHom)) [hN : N.Normal]
    (hN4 : Nat.card N = 4) (hNs : ∀ x ∈ N, x ^ 2 = 1) :
    ∃ u : unitary ℍ[ℝ],
      binaryDihedralUnitarySubgroup 2 ≤ Γ.map (MulAut.conj u).toMonoidHom ∧
      Γ.map (MulAut.conj u).toMonoidHom ≤ binaryOctahedralSubgroup := by
  let H := rotH Γ; let K := (N.map H.subtype).comap rotSp
  obtain ⟨hKΓ, _, _, hKc⟩ := lift_unitSphereRotHom_props hm1 N
  have _ := Finite.of_injective (Subgroup.inclusion hKΓ) (Subgroup.inclusion_injective hKΓ)
  have hKn (g) (hg : g ∈ Γ) (k) (hk : k ∈ K) : g * k * g⁻¹ ∈ K := by
    rcases hk with ⟨x, hx, hxk⟩
    exact ⟨⟨rotSp g, g, hg, rfl⟩ * x * ⟨rotSp g, g, hg, rfl⟩⁻¹, hN.conj_mem x hx _,
      by simp [map_mul, map_inv, hxk]⟩
  have hKp4 (k) (hk : k ∈ K) : k ^ 4 = 1 := by
    rcases hk with ⟨x, hx, hxk⟩
    rcases mem_ker_unitSphereRotHom.mp (MonoidHom.mem_ker.mpr (by
        rw [map_pow, ← hxk, ← map_pow, hNs x hx, map_one])) with h | h <;>
      [rw [show k ^ 4 = (k ^ 2) ^ 2 by rw [← pow_mul], h, one_pow];
        (rw [show k ^ 4 = (k ^ 2) ^ 2 by rw [← pow_mul], h]; ext <;> simp [sq])]
  obtain ⟨u, hu⟩ := exists_conj_Q8_of_card_eight K (by rw [hKc, hN4]) hKp4
  refine ⟨u, hu ▸ Subgroup.map_mono hKΓ, ?_⟩
  change conjG Γ u ≤ binaryOctahedralSubgroup
  rw [← normalizer_binaryDihedralUnitarySubgroup_two]; rintro _ ⟨g, hg, rfl⟩
  rw [Subgroup.mem_normalizer_iff]; intro q
  change q ∈ binaryDihedralUnitarySubgroup 2 ↔
    (u * g * u⁻¹) * q * (u * g * u⁻¹)⁻¹ ∈ binaryDihedralUnitarySubgroup 2
  rw [← hu]
  refine ⟨fun ⟨k, hk, hkq⟩ ↦ ⟨g * k * g⁻¹, hKn g hg k hk, by
      subst hkq; simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩,
    fun ⟨k, hk, hkq⟩ ↦ ⟨g⁻¹ * k * g, by simpa using hKn g⁻¹ (inv_mem hg) k hk, ?_⟩⟩
  change u * (g⁻¹ * k * g) * u⁻¹ = q
  rw [show u * (g⁻¹ * k * g) * u⁻¹ = (u * g * u⁻¹)⁻¹ * (u * k * u⁻¹) * (u * g * u⁻¹) by group,
    show u * k * u⁻¹ = _ from hkq]; group

end SphereDoubleCover
end Quaternion
end
